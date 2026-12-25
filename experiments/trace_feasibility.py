#!/usr/bin/env python3
"""Finite feasibility oracle for the selectable weak-trace condition.

A single global representative choice per labeled key is shared across all
realizable partial samples. A sample chooses one key and a distribution with
pointwise error <= 1/4 over that key's representatives.

Feasible solutions are checked independently with exact Fraction arithmetic.
A numerical MILP infeasibility status is *not* a formal nonexistence proof.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

def bit_count(x: int) -> int:
    return x.bit_count()

def submasks(mask: int):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            break
        sub = (sub - 1) & mask

def samples(rows: list[int], n: int):
    return [(m, y) for m in range(1 << n) for y in sorted({h & m for h in rows})]

def seeds(sample, budget):
    mask, labels = sample
    return [(k, labels & k) for k in submasks(mask) if bit_count(k) <= budget]

def cells(rows, key):
    mask, _ = key
    result = {}
    for i, row in enumerate(rows):
        result.setdefault(row & mask, []).append(i)
    return list(result.values())

def keystr(key):
    return f"{key[0]}:{key[1]}"

def vc_dimension(rows, n):
    best = 0
    for mask in range(1 << n):
        count = bit_count(mask)
        if count > best and len({row & mask for row in rows}) == (1 << count):
            best = count
    return best

def make_case(case, n, d):
    if case == "thresholds":
        return n, [(1 << i) - 1 for i in range(n + 1)]
    if case == "small-support":
        return n, [m for m in range(1 << n) if bit_count(m) <= d]
    if case == "stars":
        # Merge opposite orientations, retaining loops. n is the vertex count.
        edges = list(combinations(range(n), 2)) + [(v, v) for v in range(n)]
        rows = [0] + [sum(1 << i for i, edge in enumerate(edges) if v in edge)
                      for v in range(n)]
        return len(edges), rows
    raise ValueError(case)

def verify_certificate(cert):
    n = int(cert["n"])
    rows = list(map(int, cert["rows"]))
    budget = int(cert["budget"])
    if n < 0 or not rows or len(set(rows)) != len(rows) or any(h < 0 or h >= (1 << n) for h in rows):
        raise ValueError("invalid rows")
    all_samples = samples(rows, n)
    keys = sorted({k for s in all_samples for k in seeds(s, budget)})
    reps = cert["representatives"]
    solutions = cert["solutions"]
    if set(reps) != {keystr(k) for k in keys}:
        raise ValueError("representative keys incomplete")
    for k in keys:
        chosen = reps[keystr(k)]
        if len(chosen) != len(set(chosen)):
            raise ValueError(f"duplicate representatives for {k}")
        for cell in cells(rows, k):
            if len(set(cell) & set(chosen)) != 1:
                raise ValueError(f"incorrect representatives for {k}")
        if any(not isinstance(i, int) or not 0 <= i < len(rows) for i in chosen):
            raise ValueError(f"out-of-range representative for {k}")
    if set(solutions) != {keystr(s) for s in all_samples}:
        raise ValueError("missing sample solutions")
    for s in all_samples:
        rec = solutions[keystr(s)]
        k = tuple(rec["key"])
        if k not in seeds(s, budget):
            raise ValueError(f"invalid seed for {s}")
        weight = {}
        for i, num, den in rec["weights"]:
            if i in weight:
                raise ValueError("duplicate weight")
            weight[i] = Fraction(num, den)
        if set(weight) - set(reps[keystr(k)]) or any(w < 0 for w in weight.values()) or sum(weight.values()) != 1:
            raise ValueError(f"invalid distribution for {s}")
        mask, label = s
        for p in range(n):
            if mask & (1 << p):
                error = sum(w for i, w in weight.items() if (rows[i] ^ label) & (1 << p))
                if 4 * error > 1:
                    raise ValueError(f"pointwise error >1/4, sample {s}, point {p}")
    return True

def solve(rows, n, budget, time_limit, fixed_first=False):
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    from scipy.sparse import coo_matrix

    if not rows or len(set(rows)) != len(rows) or any(h < 0 or h >= (1 << n) for h in rows):
        raise ValueError("rows must be distinct n-bit integers")
    if n > 12:
        raise ValueError("this explicit oracle is limited to n <= 12")
    all_samples = samples(rows, n)
    keylist = sorted({k for s in all_samples for k in seeds(s, budget)})
    N = len(rows)
    pairs = sum(len(seeds(s, budget)) for s in all_samples)
    estimate = len(keylist)*N + pairs*(N+1)
    if estimate > 1_000_000:
        raise ValueError(f"model too large: {estimate} variables; use fewer columns")
    lower, upper, integ = [], [], []
    ii, jj, vv, lo, hi = [], [], [], [], []
    def var(binary=False, l=0., u=1.):
        k = len(lower); lower.append(l); upper.append(u); integ.append(int(binary))
        return k
    def con(terms, lb=-np.inf, ub=np.inf):
        idx = len(lo); lo.append(lb); hi.append(ub)
        for j, c in terms:
            if c:
                ii.append(idx); jj.append(j); vv.append(c)
    x = {}
    for k in keylist:
        for cell in cells(rows, k):
            for h in cell:
                flag = int(h == cell[0])
                x[k,h] = var(True, flag, flag) if fixed_first else var(True)
            con([(x[k,h], 1) for h in cell], 1, 1)
    y, w = {}, {}
    for s in all_samples:
        ks = seeds(s, budget)
        for k in ks:
            y[s,k] = var(True)
            for h in range(N):
                w[s,k,h] = var()
                con([(w[s,k,h], 1),(x[k,h], -1)], ub=0)
            con([(w[s,k,h],1) for h in range(N)]+[(y[s,k],-1)],0,0)
            mask, labels = s
            for p in range(n):
                if mask & (1 << p):
                    con([(w[s,k,h],4) for h in range(N) if (rows[h]^labels)&(1<<p)] +
                        [(y[s,k],-1)], ub=0)
        con([(y[s,k],1) for k in ks],1,1)
    mat = coo_matrix((vv,(ii,jj)),shape=(len(lo),len(lower))).tocsc()
    res = milp(np.zeros(len(lower)),integrality=np.array(integ),bounds=Bounds(lower,upper),
               constraints=LinearConstraint(mat,lo,hi),options={"time_limit":float(time_limit)})
    report = {"n":n,"hypotheses":N,"vc":vc_dimension(rows,n),"budget":budget,
              "samples":len(all_samples),"keys":len(keylist),"variables":len(lower),
              "constraints":len(lo),"fixed_first":fixed_first,"solver_status":int(res.status),
              "message":str(res.message),"exact_feasible_certificate":False}
    if res.x is None:
        report["interpretation"] = "No exact certificate; numerical solver status only."
        return report, None
    X = res.x
    reps = {keystr(k):[i for i in range(N) if X[x[k,i]] > .5] for k in keylist}
    solutions = {}
    try:
        for s in all_samples:
            selected = [k for k in seeds(s,budget) if X[y[s,k]] > .5]
            if len(selected) != 1:
                raise ValueError("integer seed choice not recovered")
            k = selected[0]
            weights = []
            for h in reps[keystr(k)]:
                weight = Fraction(float(X[w[s,k,h]])).limit_denominator(1_000_000)
                if weight:
                    weights.append([h,weight.numerator,weight.denominator])
            solutions[keystr(s)] = {"key":list(k),"weights":weights}
        cert = {"n":n,"rows":rows,"budget":budget,"representatives":reps,"solutions":solutions}
        verify_certificate(cert)
    except (ValueError,ZeroDivisionError) as ex:
        report["interpretation"] = f"Numerical solution not certified exactly: {ex}"
        return report, None
    report["exact_feasible_certificate"] = True
    report["interpretation"] = "Exact rational certificate checked for every realizable partial sample."
    return report, cert

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--case",choices=["thresholds","small-support","stars"],default="stars")
    p.add_argument("--n",type=int,default=3)
    p.add_argument("--d",type=int,default=2)
    p.add_argument("--budget",type=int,default=1)
    p.add_argument("--time-limit",type=float,default=60)
    p.add_argument("--fixed-first",action="store_true")
    p.add_argument("--output",type=Path)
    p.add_argument("--verify",type=Path)
    a = p.parse_args()
    if a.verify:
        verify_certificate(json.loads(a.verify.read_text(encoding="utf-8")))
        print("Exact certificate verified.")
        return
    n,rows=make_case(a.case,a.n,a.d)
    report,cert=solve(rows,n,a.budget,a.time_limit,a.fixed_first)
    if cert is not None and a.output:
        a.output.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))

if __name__ == "__main__":
    main()

