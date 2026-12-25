#!/usr/bin/env python3
"""Exact primal/dual check for common-price mass in the multi-gate toy LP.

Each branch must receive unit charge. A gate covers at most k branches;
a feature charges its own branch at 1/n. Uniform weights on k-subsets
achieve m/k; assigning dual weight 1/k to each branch certifies optimality.
This check addresses the price LP, not entropy or compression itself.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json

def verify(cert):
    if "cases" in cert:
        return all(verify(case) for case in cert["cases"])
    m,k,n = (cert[x] for x in ("m","k","n"))
    if not 1<=k<=m or n<1:
        raise ValueError("invalid dimensions")
    price = Fraction(1,comb(m-1,k-1))
    dual = Fraction(1,k)
    loads = [Fraction() for _ in range(m)]
    total = Fraction()
    for gate in combinations(range(m),k):
        total += price
        for b in gate:
            loads[b] += price
    # Each smaller gate and feature satisfies its dual unit-cost constraint.
    for size in range(k+1):
        assert size*dual<=1
    assert dual/Fraction(n)<=1
    assert all(x==1 for x in loads)
    assert total == m*dual == Fraction(cert["optimum"])
    return True

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("file",type=Path)
    args=p.parse_args()
    data=json.loads(args.file.read_text(encoding="utf-8"))
    for case in data["cases"]:
        verify(case)
    print(f"Verified {len(data['cases'])} exact common-price LP optima")
