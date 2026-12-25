#!/usr/bin/env python3
"""Exact seed-only prior feasibility via the stronger density-cap certificate.

One prior per retained sample key is shared across all realizable partial samples.
A sample picks a single key and a law q with 3/4 pointwise accuracy and
q(h) <= 2**B * prior(key,h). This entails KL <= B bits. Positive results
are independently checked with Fraction arithmetic; UNSAT is a solver result
for the density-cap formulation only, not a KL or compression lower bound.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import itertools
import json
from pathlib import Path
from trace_feasibility import samples, seeds, keystr, make_case

def instance(case,n,counts):
    if case=="hard":
        return 4,[3,4,9,10,12,15]
    if case=="clones":
        # Projection onto group coordinates only: repeated rows represent
        # distinct hypotheses distinguished by private clone coordinates.
        return len(counts),[0]+[1<<i for i,c in enumerate(counts) for _ in range(c)]
    return make_case(case,n,2)

def feasible_indices(rows,k,mode):
    return [i for i,h in enumerate(rows) if mode in ("free","uniform-all") or h&k[0]==k[1]]

def solve(rows,n,r,B,mode="free",timeout=30000):
    import z3
    ss=samples(rows,n)
    kk=sorted({k for s in ss for k in seeds(s,r)})
    solver=z3.Solver()
    solver.set(timeout=timeout)
    M=2**B
    p={}
    for j,k in enumerate(kk):
        ii=feasible_indices(rows,k,mode)
        if not ii:
            raise ValueError("unrealizable key")
        if mode=="uniform-version":
            p[k]=[z3.RealVal("1/"+str(len(ii))) if i in ii else z3.RealVal(0) for i in range(len(rows))]
        elif mode=="uniform-all":
            p[k]=[z3.RealVal("1/"+str(len(rows))) for _ in rows]
        else:
            p[k]=[z3.Real(f"p_{j}_{i}") for i in range(len(rows))]
            solver.add(*(v>=0 for v in p[k]),z3.Sum(p[k])==1)
            if mode=="version":
                solver.add(*(p[k][i]==0 for i in range(len(rows)) if i not in ii))
    data={}
    for j,s in enumerate(ss):
        ks=seeds(s,r)
        flags=[z3.Bool(f"choose_{j}_{ki}") for ki in range(len(ks))]
        solver.add(z3.PbEq([(flag,1) for flag in flags],1))
        Q=[]
        for ki,k in enumerate(ks):
            q=[z3.Real(f"q_{j}_{ki}_{i}") for i in range(len(rows))]
            flag=flags[ki]
            solver.add(z3.Sum(q)==z3.If(flag,z3.RealVal(1),z3.RealVal(0)))
            solver.add(*(v>=0 for v in q))
            solver.add(*(q[i]<=M*p[k][i] for i in range(len(rows))))
            mask,label=s
            for x in range(n):
                if mask>>x&1:
                    correct=[q[i] for i,h in enumerate(rows) if (h^label)>>x&1==0]
                    solver.add(4*z3.Sum(correct)>=z3.If(flag,z3.RealVal(3),z3.RealVal(0)))
            Q.append(q)
        data[s]=(ks,flags,Q)
    answer=solver.check()
    if answer!=z3.sat:
        return str(answer),None
    mdl=solver.model()
    def frac(v):
        f=mdl.eval(v,model_completion=True)
        return [f.numerator_as_long(),f.denominator_as_long()]
    priors={keystr(k):[frac(v) for v in p[k]] for k in kk}
    solutions={}
    for s,(ks,flags,Q) in data.items():
        j=next(j for j,z in enumerate(flags) if z3.is_true(mdl.eval(z)))
        solutions[keystr(s)]={"key":list(ks[j]),"q":[frac(v) for v in Q[j]]}
    cert={"kind":"density-cap-prior-v1","n":n,"rows":rows,"seed_budget":r,
          "radius_bits":B,"mode":mode,"priors":priors,"solutions":solutions}
    verify(cert)
    return "sat",cert

def verify(cert):
    n,rows,r,B,mode=(cert[x] for x in ("n","rows","seed_budget","radius_bits","mode"))
    if not isinstance(n,int) or n<0 or not rows or any(not isinstance(h,int) or not 0<=h<2**n for h in rows):
        raise ValueError("invalid rows")
    if not isinstance(r,int) or not isinstance(B,int) or r<0 or B<0 or mode not in ("free","version","uniform-version","uniform-all"):
        raise ValueError("invalid parameters")
    # independent enumeration of all ternary partial labelings, not the solver's sample helper
    full={}
    for labels in itertools.product((None,0,1),repeat=n):
        mask=sum(1<<i for i,v in enumerate(labels) if v is not None)
        lab=sum(1<<i for i,v in enumerate(labels) if v==1)
        if any(h&mask==lab for h in rows):
            full[keystr((mask,lab))]=(mask,lab)
    keys={keystr((mask,lab)):(mask,lab) for mask,lab in full.values() if mask.bit_count()<=r}
    if set(cert["solutions"])!=set(full) or set(cert["priors"])!=set(keys):
        raise ValueError("sample/key inventory mismatch")
    def vector(raw):
        p=[Fraction(a,b) for a,b in raw]
        if len(p)!=len(rows) or any(x<0 for x in p) or sum(p)!=1:
            raise ValueError("not a probability vector")
        return p
    P={}
    for kname,(km,kl) in keys.items():
        p=vector(cert["priors"][kname])
        good=[i for i,h in enumerate(rows) if h&km==kl]
        if mode in ("version","uniform-version") and any(x and i not in good for i,x in enumerate(p)):
            raise ValueError("prior outside version space")
        if mode=="uniform-version" and any(x!=(Fraction(1,len(good)) if i in good else 0) for i,x in enumerate(p)):
            raise ValueError("not uniform version prior")
        if mode=="uniform-all" and any(x!=Fraction(1,len(rows)) for x in p):
            raise ValueError("not uniform all prior")
        P[kname]=p
    for name,(mask,lab) in full.items():
        row=cert["solutions"][name]
        km,kl=row["key"]
        if km&mask!=km or kl!=lab&km or km.bit_count()>r:
            raise ValueError("invalid retained sample key")
        q=vector(row["q"])
        p=P[keystr((km,kl))]
        if any(x>2**B*y for x,y in zip(q,p)):
            raise ValueError("density cap exceeded")
        for x in range(n):
            if mask>>x&1 and 4*sum(q[i] for i,h in enumerate(rows) if (h^lab)>>x&1==0)<3:
                raise ValueError("pointwise weak law failed")
    return len(full)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--case",choices=("hard","thresholds","stars","small-support","clones"),default="hard")
    p.add_argument("--n",type=int,default=4)
    p.add_argument("--counts",default="1,4,16")
    p.add_argument("--r",type=int,default=1)
    p.add_argument("--B",type=int,default=1)
    p.add_argument("--mode",choices=("free","version","uniform-version","uniform-all"),default="free")
    p.add_argument("--frontier",action="store_true")
    p.add_argument("--max-r",type=int,default=2)
    p.add_argument("--max-B",type=int,default=4)
    p.add_argument("--timeout",type=int,default=30000)
    p.add_argument("--output",type=Path)
    p.add_argument("--verify",type=Path)
    a=p.parse_args()
    if a.verify:
        cert=json.loads(a.verify.read_text(encoding="utf-8"))
        print("verified",verify(cert),"realizable partial samples")
        return
    n,rows=instance(a.case,a.n,[int(v) for v in a.counts.split(",")])
    if a.frontier:
        for r in range(a.max_r+1):
            for B in range(a.max_B+1):
                status,cert=solve(rows,n,r,B,a.mode,a.timeout)
                print(json.dumps({"case":a.case,"mode":a.mode,"r":r,"B":B,"status":status,
                                  "verified_samples":verify(cert) if cert else None}),flush=True)
                if cert:
                    if a.output:
                        output=a.output.with_name(a.output.stem+f"-r{r}-B{B}"+a.output.suffix)
                        output.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")
                    break
        return
    status,cert=solve(rows,n,a.r,a.B,a.mode,a.timeout)
    print(json.dumps({"case":a.case,"mode":a.mode,"r":a.r,"B":a.B,"status":status,
                      "verified_samples":verify(cert) if cert else None}))
    if a.output and cert:
        a.output.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
