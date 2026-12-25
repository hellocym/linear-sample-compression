#!/usr/bin/env python3
"""Exact finite XOR-factor search. Test containment in the XOR sum of k
VC<=1 families. Positive certificates are checked independently; solver
UNSAT is not a Lean proof of noncontainment.
"""
from __future__ import annotations
import argparse
import itertools
import json
import random
from pathlib import Path

def projection(row,coords):
    return sum(((row>>x)&1)<<j for j,x in enumerate(coords))

def vc_at_most(rows,n,d):
    return all(len({projection(h,c) for h in rows}) < 2**(d+1)
               for c in itertools.combinations(range(n),d+1))

def solve(rows,n,k=2,timeout=15000):
    import z3
    origin=rows[0]
    shifted=[h^origin for h in rows]
    N=1<<n
    S=z3.Solver()
    S.set(timeout=timeout)
    A=[[z3.Bool(f"a_{i}_{h}") for h in range(N)] for i in range(k)]
    for i in range(k):
        S.add(A[i][0])
        # 00 is present, so one nonzero pair pattern must be absent.
        for x,y in itertools.combinations(range(n),2):
            S.add(z3.Or(*(z3.And(*(z3.Not(A[i][h]) for h in range(N)
                       if projection(h,(x,y))==t)) for t in (1,2,3))))
        S.add(z3.PbLe([(v,1) for v in A[i]],n+1))
    if k==2:
        for h in shifted:
            S.add(z3.Or(*(z3.And(A[0][a],A[1][a^h]) for a in range(N))))
    else:
        # accumulate all possible XORs in k stages
        prev=[z3.BoolVal(h==0) for h in range(N)]
        for i in range(k):
            out=[z3.Bool(f"reach_{i}_{h}") for h in range(N)]
            for h in range(N):
                S.add(out[h]==z3.Or(*(z3.And(prev[a],A[i][a^h]) for a in range(N))))
            prev=out
        S.add(*(prev[h] for h in shifted))
    res=S.check()
    if res!=z3.sat:
        return str(res),None
    mdl=S.model()
    factors=[[h for h in range(N) if z3.is_true(mdl.eval(A[i][h],model_completion=True))] for i in range(k)]
    factors[0]=[a^origin for a in factors[0]]
    cert={"n":n,"rows":rows,"factors":factors}
    verify(cert)
    return "sat",cert

def verify(cert):
    n,rows,factors=(cert[k] for k in ("n","rows","factors"))
    if not rows or len(rows)!=len(set(rows)) or not factors or any(not 0<=x<2**n for x in rows) or not vc_at_most(rows,n,2):
        raise ValueError("invalid instance")
    for F in factors:
        if not F or len(F)!=len(set(F)) or any(not 0<=x<2**n for x in F) or not vc_at_most(F,n,1):
            raise ValueError("invalid factor")
    R={0}
    for F in factors:
        R={a^b for a in R for b in F}
    if not set(rows)<=R:
        raise ValueError("factor containment failed")
    return True

def random_maximal_vc2(n,rng):
    rows=[0]
    cand=list(range(1,1<<n))
    rng.shuffle(cand)
    coords=list(itertools.combinations(range(n),3))
    seen=[1 for c in coords]
    for h in cand:
        new=[s|(1<<projection(h,c)) for s,c in zip(seen,coords)]
        if 255 not in new:
            rows.append(h); seen=new
    return sorted(rows)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--n",type=int,default=6)
    p.add_argument("--k",type=int,default=2)
    p.add_argument("--rows",default=None)
    p.add_argument("--count",type=int,default=20)
    p.add_argument("--seed",type=int,default=20261225)
    p.add_argument("--timeout",type=int,default=15000)
    p.add_argument("--output",type=Path)
    p.add_argument("--verify",type=Path)
    a=p.parse_args()
    if a.verify:
        verify(json.loads(a.verify.read_text(encoding="utf-8")))
        print("verified XOR containment")
        return
    rng=random.Random(a.seed)
    cases=([list(map(int,a.rows.split(",")))] if a.rows else
           [random_maximal_vc2(a.n,rng) for _ in range(a.count)])
    stats={}
    best=None
    for rows in cases:
        status,cert=solve(rows,a.n,a.k,a.timeout)
        stats[status]=stats.get(status,0)+1
        if cert and (best is None or len(rows)>len(best["rows"])):
            best=cert
        print(json.dumps({"n":a.n,"k":a.k,"size":len(rows),"status":status,
                          "rows":rows if status=="unsat" else None}),flush=True)
        if status=="unsat":
            break
    print(json.dumps(stats))
    if a.output and best:
        a.output.write_text(json.dumps(best,indent=2)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
