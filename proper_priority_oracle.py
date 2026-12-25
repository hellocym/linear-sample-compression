#!/usr/bin/env python3
"""Exact fixed-priority proper learner benchmark on an all-negative sample.
A key K exposes every first-consistent output on every subset of K. SAT laws
and per-key UNSAT certificates are checked using independent integer arithmetic.
"""
import argparse
import itertools
import json
import random
from pathlib import Path

def keys(n, k):
    for xs in itertools.combinations(range(n),k):
        yield sum(1<<x for x in xs)

def outputs(rows, key):
    # For a row r to be the first fitting output, K\r must hit all earlier rows.
    return tuple(i for i,r in enumerate(rows)
                 if all(p & (key & ~r) for p in rows[:i]))

def outputs_independent(rows,key):
    found=set()
    sub=key
    while True:
        found.add(next(i for i,r in enumerate(rows) if r&sub==0))
        if not sub: break
        sub=(sub-1)&key
    return tuple(sorted(found))

def solve(rows, pool, n):
    import z3
    if 0 in (rows[i] for i in pool):
        return ("law", [[i,1] for i in pool if rows[i]==0])
    q=[z3.Int(f"q{i}") for i in range(len(pool))]
    total=z3.Sum(q)
    S=z3.Solver()
    S.add(*(v>=0 for v in q),total>0)
    for x in range(n):
        S.add(4*z3.Sum([q[j] for j,i in enumerate(pool) if rows[i]>>x&1])<=total)
    if S.check()==z3.sat:
        model=S.model()
        return "law",[[i,model.eval(q[j]).as_long()] for j,i in enumerate(pool)]
    w=[z3.Int(f"w{x}") for x in range(n)]
    total=z3.Sum(w)
    V=z3.Solver()
    V.add(*(v>=0 for v in w),total>0)
    for i in pool:
        V.add(4*z3.Sum([w[x] for x in range(n) if rows[i]>>x&1])>=total+1)
    if V.check()!=z3.sat:
        raise RuntimeError("no exact alternative certificate")
    return "witness",[V.model().eval(v).as_long() for v in w]

def verify(cert):
    n,rows=cert["n"],cert["rows"]
    if len(rows)!=len(set(rows)) or rows[-1]!=0 or any(not 0<=r<1<<n for r in rows):
        raise ValueError("invalid rows")
    key=cert["key"]
    pool=outputs_independent(rows,key)
    law=cert["law"]
    if len(set(i for i,w in law))!=len(law) or any(i not in pool or w<0 for i,w in law):
        raise ValueError("invalid law support")
    total=sum(w for i,w in law)
    if total<=0 or any(4*sum(w for i,w in law if rows[i]>>x&1)>total for x in range(n)):
        raise ValueError("law is not 3/4-accurate")
    lower=cert["lower_budget"]
    if lower>=0:
        if key.bit_count()!=lower+1:
            raise ValueError("wrong lower budget")
        allkeys=set(keys(n,lower))
        ws=cert["witnesses"]
        if set(map(int,ws))!=allkeys:
            raise ValueError("incomplete key enumeration")
        for k in allkeys:
            w=ws[str(k)]
            if len(w)!=n or any(x<0 for x in w) or not sum(w):
                raise ValueError("invalid weight vector")
            if any(4*sum(w[x] for x in range(n) if rows[i]>>x&1)<=sum(w)
                   for i in outputs_independent(rows,k)):
                raise ValueError("witness failed")
    return True

def optimum(rows,n,max_b):
    cache={}
    last={}
    for b in range(max_b+1):
        ws={}
        for key in keys(n,b):
            pool=outputs(rows,key)
            if pool not in cache:
                cache[pool]=solve(rows,pool,n)
            kind,value=cache[pool]
            if kind=="law":
                cert={"n":n,"rows":rows,"key":key,"law":value,
                      "lower_budget":b-1,"witnesses":last}
                verify(cert)
                return cert
            ws[str(key)]=value
        last=ws
    return None

def sparse(d):
    n=4*d
    rows=list(keys(n,d))+[0]
    return n,sorted(rows[:-1])+[0]

def plane(q,seed):
    # Prime q, normalized homogeneous triples.
    P=[v for v in itertools.product(range(q),repeat=3) if any(v)
       and next(x for x in v if x)!=0
       and next(x for x in v if x)==1]
    lines=[sum(1<<i for i,x in enumerate(P) if sum(a*b for a,b in zip(v,x))%q==0)
           for v in P]
    if len(set(lines))!=q*q+q+1:
        raise ValueError("invalid projective plane")
    R=random.Random(seed)
    R.shuffle(lines)
    sing=[1<<i for i in range(len(P))]
    R.shuffle(sing)
    return len(P),lines+sing+[0]

def vc_two(rows,n):
    return (any(len({tuple(r>>i&1 for i in xs) for r in rows})==4 for xs in itertools.combinations(range(n),2))
            and all(len({tuple(r>>i&1 for i in xs) for r in rows})<8 for xs in itertools.combinations(range(n),3)))

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--case",choices=("sparse","plane"),default="sparse")
    p.add_argument("--d",type=int,default=2)
    p.add_argument("--q",type=int,default=3)
    p.add_argument("--seed",type=int,default=20261225)
    p.add_argument("--max-budget",type=int,default=8)
    p.add_argument("--scan",type=int,default=0,help="scan plane seeds 0 through scan-1; save a hardest certificate")
    p.add_argument("--output",type=Path)
    p.add_argument("--verify",type=Path)
    a=p.parse_args()
    if a.verify:
        cert=json.loads(a.verify.read_text())
        verify(cert)
        print("verified optimal common key",cert["key"].bit_count())
        return
    if a.scan:
        if a.case!="plane" or a.scan<1:
            p.error("--scan requires a positive count and --case plane")
        best=None
        results=[]
        for seed in range(a.scan):
            n,rows=plane(a.q,seed)
            cert=optimum(rows,n,a.max_budget)
            opt=None if cert is None else cert["key"].bit_count()
            results.append([seed,opt])
            if cert and (best is None or opt>best["key"].bit_count()):
                best=cert
        print(json.dumps({"case":"plane","q":a.q,"results":results}))
        if best and a.output:
            a.output.write_text(json.dumps(best,indent=2)+"\n")
        return
    n,rows=sparse(a.d) if a.case=="sparse" else plane(a.q,a.seed)
    cert=optimum(rows,n,a.max_budget)
    print(json.dumps({"case":a.case,"n":n,"row_count":len(rows),"vc_two":vc_two(rows,n),
                      "optimal_key":None if cert is None else cert["key"].bit_count(),
                      "certified_lower_keys":None if cert is None else len(cert["witnesses"])}))
    if cert and a.output:
        a.output.write_text(json.dumps(cert,indent=2)+"\n")

if __name__=="__main__":
    main()
