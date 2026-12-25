#!/usr/bin/env python3
"""Exact weighted-tail seed/prior feasibility for domains of at most nine points.

All rational sample weights are handled by the closed form for error 1/8.
SAT certificates are solver-independent; solver UNSAT is NOT itself a proof.
"""
from fractions import Fraction
from itertools import combinations, product
import argparse
import json
from pathlib import Path
from trace_feasibility import samples, seeds, keystr, vc_dimension

def rows_case(case):
    if case=="gap9":
        return 9,[0]+[1<<i for i in range(4)]+[(1<<i)|(1<<j) for i,j in combinations(range(4,9),2)]
    if case=="onehot8":
        return 8,[0]+[1<<i for i in range(8)]
    if case=="hard4":
        return 4,[3,4,9,10,12,15]
    raise ValueError(case)

def tests(rows, sample, exact=False):
    """All minimal good row sets; each is attained by a rational weighting."""
    mask,label=sample
    coords=[i for i in range(mask.bit_length()) if mask>>i&1]
    errors=[(h^label)&mask for h in rows]
    def rowmask(pred):
        return sum(1<<i for i,e in enumerate(errors) if pred(e))
    m=len(coords)
    if exact or m<=7:
        return (rowmask(lambda e:e==0),)
    if m==8:
        raw=[rowmask(lambda e:e&~(1<<i)==0) for i in coords]
    elif m==9:
        raw=[]
        for i,j in combinations(coords,2):
            t=(1<<i)|(1<<j)
            raw.append(rowmask(lambda e:e&~t==0))
        for L in combinations(coords,3):
            t=sum(1<<i for i in L)
            raw.append(rowmask(lambda e:e==0 or (e.bit_count()==1 and e&t==e)))
    else:
        raise ValueError("closed form only for at most nine sample points")
    kept=[]
    for m in sorted(set(raw),key=lambda x:(x.bit_count(),x)):
        if not any(q&m==q for q in kept):
            kept.append(m)
    return tuple(kept)

def solve(rows,n,r,B,mode,exact=False,timeout=60000):
    import z3
    ss=samples(rows,n)
    kk=sorted({k for s in ss for k in seeds(s,r)})
    solver=z3.Solver()
    solver.set(timeout=timeout)
    p={}
    for j,k in enumerate(kk):
        p[k]=[z3.Real(f"p_{j}_{i}") for i in range(len(rows))]
        solver.add(*(v>=0 for v in p[k]),z3.Sum(p[k])==1)
        if mode=="version":
            solver.add(*(p[k][i]==0 for i,h in enumerate(rows) if h&k[0]!=k[1]))
    cache={}
    threshold=z3.RealVal(f"1/{2**B}")
    def test(k,m):
        key=k,m
        if key not in cache:
            cache[key]=z3.Sum([v for i,v in enumerate(p[k]) if m>>i&1])>=threshold
        return cache[key]
    hist={}
    for s in ss:
        sets=tests(rows,s,exact)
        hist[len(sets)]=hist.get(len(sets),0)+1
        solver.add(z3.Or([z3.And([test(k,m) for m in sets]) for k in seeds(s,r)]))
    ans=solver.check()
    stats={"samples":len(ss),"keys":len(kk),"distinct_constraints":len(cache),"test_histogram":hist}
    if ans!=z3.sat:
        return str(ans),None,stats
    mdl=solver.model()
    def frac(v):
        f=mdl.eval(v,model_completion=True)
        return [f.numerator_as_long(),f.denominator_as_long()]
    cert={"kind":"exact-weighted-tail-prior-v1","n":n,"rows":rows,"r":r,"B":B,"mode":mode,
          "exact":exact,"priors":{keystr(k):[frac(v) for v in p[k]] for k in kk}}
    verify(cert)
    return "sat",cert,stats

def verify(cert):
    # Independent enumeration of all ternary partial samples, and the full
    # unpruned rational test family (not the solver's minimal-set code).
    n,rows,r,B,mode,exact=(cert[x] for x in ("n","rows","r","B","mode","exact"))
    assert 0<=n<=9 and r>=0 and B>=0 and mode in ("free","version")
    assert rows and len(set(rows))==len(rows) and all(0<=h<1<<n for h in rows)
    all_samples=[]
    for lab in product((None,0,1),repeat=n):
        mask=sum(1<<i for i,y in enumerate(lab) if y is not None)
        val=sum(1<<i for i,y in enumerate(lab) if y==1)
        if any(h&mask==val for h in rows):
            all_samples.append((mask,val))
    keys={(m,l) for m,l in all_samples if m.bit_count()<=r}
    assert set(cert["priors"])=={keystr(k) for k in keys}
    P={}
    for m,l in keys:
        v=[Fraction(a,b) for a,b in cert["priors"][keystr((m,l))]]
        assert len(v)==len(rows) and sum(v)==1 and min(v)>=0
        if mode=="version":
            assert all(x==0 or h&m==l for x,h in zip(v,rows))
        P[m,l]=v
    threshold=Fraction(1,2**B)
    for mask,lab in all_samples:
        S=[i for i in range(n) if mask>>i&1]
        m=len(S)
        # Eighth threshold in integer units; each displayed test is an actual
        # nonnegative weighting whose units sum to 1. Empty sample is trivial.
        W=[]
        if exact:
            preds=[[(h^lab)&mask==0 for h in rows]]
        else:
            if m==0:
                W=[{}]
            elif m<=7:
                W=[{i:1 for i in S}]
            elif m==8:
                W=[{i:1 for i in S if i!=j} for j in S]
            else:
                # pairs zero, other seven equal: passing iff E subset pair.
                W.extend({i:1 for i in S if i not in L} for L in combinations(S,2))
                # Integer units: 3 low, 5 high, total 39; low 3/39<1/8,
                # high 5/39>1/8, two low 6/39>1/8.
                W.extend({i:3 if i in L else 5 for i in S} for L in combinations(S,3))
            preds=[[8*sum(v for i,v in w.items() if (h^lab)>>i&1)<=sum(w.values())
                    for h in rows] for w in W]
        eligible=[k for k in keys if k[0]&mask==k[0] and k[1]==lab&k[0]]
        assert any(all(sum(x for x,ok in zip(P[k],good) if ok)>=threshold for good in preds)
                   for k in eligible),f"no common key: {(mask,lab)}"
    return len(all_samples)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--case",choices=("gap9","onehot8","hard4"),default="gap9")
    ap.add_argument("--r",type=int,default=1)
    ap.add_argument("--B",type=int,default=1)
    ap.add_argument("--mode",choices=("free","version"),default="free")
    ap.add_argument("--exact",action="store_true")
    ap.add_argument("--timeout",type=int,default=60000)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--verify",type=Path)
    a=ap.parse_args()
    if a.verify:
        print("verified",verify(json.loads(a.verify.read_text(encoding="utf-8"))))
        return
    n,rows=rows_case(a.case)
    ans,cert,stats=solve(rows,n,a.r,a.B,a.mode,a.exact,a.timeout)
    print(json.dumps(dict(case=a.case,r=a.r,B=a.B,mode=a.mode,exact=a.exact,vc=vc_dimension(rows,n),
                          status=ans,**stats)),flush=True)
    if cert and a.output:
        a.output.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")
if __name__=="__main__":
    main()
