#!/usr/bin/env python3
"""Fixed lists per trace cell, with exact-fit coverage (stronger than weak law).
Positive certificates are independently checked on all realizable partial samples.
A solver UNSAT is only a negative result for exact-fit lists, not weak laws.
"""
import argparse
import itertools
import json
from pathlib import Path
from trace_feasibility import samples, seeds, cells, keystr, vc_dimension

def solve(rows, n, budget, cap):
    import z3
    ss = samples(rows, n)
    keys = sorted({k for s in ss for k in seeds(s, budget)})
    selected = {(k,h): z3.Bool(f"v_{k[0]}_{k[1]}_{h}") for k in keys for h in range(len(rows))}
    solver = z3.Solver()
    solver.set(timeout=20000)
    for k in keys:
        for cell in cells(rows,k):
            vars_ = [selected[k,h] for h in cell]
            solver.add(z3.Or(*vars_))
            solver.add(z3.PbLe([(v,1) for v in vars_],cap))
    for s in ss:
        mask, label = s
        solver.add(z3.Or(*(selected[k,h] for k in seeds(s,budget)
                           for h,row in enumerate(rows) if (row^label)&mask == 0)))
    res = solver.check()
    if res != z3.sat:
        return str(res), None
    m = solver.model()
    pools = {keystr(k): [h for h in range(len(rows))
                         if z3.is_true(m.eval(selected[k,h],model_completion=True))] for k in keys}
    cert = {"n":n, "rows":rows, "budget":budget, "cap":cap, "pools":pools}
    count = verify(cert)
    return "sat", cert | {"verified_samples":count}

def verify(cert):
    n, rows, budget, cap, pools = (cert[k] for k in ("n","rows","budget","cap","pools"))
    if not (n>=0 and rows and len(set(rows))==len(rows) and budget>=0 and cap>=1):
        raise ValueError("invalid instance")
    if any(not isinstance(r,int) or not 0<=r<1<<n for r in rows):
        raise ValueError("invalid row")
    full = []
    for labels in itertools.product((None,0,1), repeat=n):
        mask = sum(1<<i for i,v in enumerate(labels) if v is not None)
        lab = sum(1<<i for i,v in enumerate(labels) if v == 1)
        fits = {j for j,r in enumerate(rows) if r&mask==lab}
        if fits:
            full.append((mask,lab,fits))
    keys = {(mask,lab) for mask,lab,_ in full if mask.bit_count()<=budget}
    if set(pools) != {keystr(k) for k in keys}:
        raise ValueError("missing or extra key")
    for mask,lab in keys:
        P = pools[keystr((mask,lab))]
        if len(set(P)) != len(P) or any(not isinstance(j,int) or not 0<=j<len(rows) for j in P):
            raise ValueError("invalid representative")
        for trace in {r&mask for r in rows}:
            count = sum((rows[j]&mask)==trace for j in P)
            if not 1<=count<=cap:
                raise ValueError("trace cell list count")
    for mask,lab,fits in full:
        if not any((km&mask)==km and (lab&km)==kl and fits.intersection(pools[keystr((km,kl))])
                   for km,kl in keys):
            raise ValueError("uncovered sample")
    if "verified_samples" in cert and cert["verified_samples"] != len(full):
        raise ValueError("incorrect sample count")
    return len(full)

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--rows",default="3,4,9,10,12,15")
    p.add_argument("--n",type=int,default=4)
    p.add_argument("--budget",type=int,default=1)
    p.add_argument("--cap",type=int,default=2)
    p.add_argument("--output",type=Path)
    p.add_argument("--verify",type=Path)
    a = p.parse_args()
    if a.verify:
        cert=json.loads(a.verify.read_text(encoding="utf-8"))
        print("verified",verify(cert),"realizable partial samples")
        return
    rows=[int(s) for s in a.rows.split(",")]
    status,cert=solve(rows,a.n,a.budget,a.cap)
    print(json.dumps({"status":status,"vc":vc_dimension(rows,a.n),"budget":a.budget,
                      "cap":a.cap,"verified_samples":cert and cert["verified_samples"]}))
    if a.output and cert:
        a.output.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
