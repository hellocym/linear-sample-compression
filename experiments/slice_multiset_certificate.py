#!/usr/bin/env python3
"""Solver-free certificates: joint slice descent and minimum multiset witness."""
from itertools import combinations
from math import comb
import json
from pathlib import Path

def bitsets(n, k):
    private = (1 << n) - 1
    subsets = list(combinations(range(n), k))
    rows = [0]
    bases = []
    for idx, A in enumerate(subsets):
        start = n + 3*idx
        block = tuple(range(start, start+3))
        bases.append((A, block))
        rows.extend(pattern << start for pattern in range(1, 7))
        rows.extend((7 << start) | (private ^ (1 << y))
                    for y in range(n) if y not in A)
    return n+3*len(subsets), rows, bases

def shatters(columns, block, domain):
    parts = [domain]
    for x in block:
        col = columns[x]
        nextparts = []
        for p in parts:
            a, b = p & col, p & ~col
            if not (a and b):
                return False
            nextparts.extend((a,b))
        parts = nextparts
    return True

def slice_statistics(n):
    k = n//2
    width, rows, bases = bitsets(n,k)
    full = (1 << len(rows)) - 1
    cols = [sum(1 << i for i,r in enumerate(rows) if r>>x&1) for x in range(width)]
    # Independently verify the ambient VC dimension by all 4-point tests.
    assert not any(shatters(cols,U,full) for U in combinations(range(width),4))
    base_map = {U: A for A,U in bases}
    pure = mixed = 0
    minbad = n
    bads = []
    for U in combinations(range(width),3):
        if not shatters(cols,U,full):
            continue
        bad = {y for y in range(width) if not shatters(cols,U,full & ~cols[y])}
        minbad = min(minbad,len(bad & set(range(n))))
        bads.append(bad)
        if U in base_map:
            pure += 1
            assert bad == set(base_map[U]) | set(U)
        else:
            mixed += 1
            assert set(range(n)) <= bad
    assert pure == comb(n,k)
    # Exact minimum: enumerate private choices, then count disjoint base blocks
    # that require an additional chosen coordinate. This lower bound matches
    # an explicit all-private transversal, including every mixed block.
    lower = min(len(T)+sum(not set(T).intersection(A) for A,U in bases)
                for r in range(n+1) for T in combinations(range(n),r))
    witness = set(range(n-k+1))
    assert lower == len(witness) and all(witness & B for B in bads)
    # Check every pair of private zero labels drops VC from 3 to exactly 2.
    for x,y in combinations(range(n),2):
        reduced = full & ~cols[x] & ~cols[y]
        assert not any(shatters(cols,U,reduced) for U in combinations(range(width),3))
        assert shatters(cols,bases[0][1][:2],reduced)
    return dict(n=n,k=k,coordinates=width,rows=len(rows),max_blocks=pure+mixed,
                pure=pure,mixed=mixed,min_bad_private=minbad,transversal=lower,after_two=2)

def vectors(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in vectors(total-i,n-1):
                yield (i,)+tail

def minimum_multiset():
    checked=0
    good=[]
    for total in range(1,14):
        for a in vectors(total,9):
            checked += 1
            if any(8*x<=total for x in a[:4]):
                continue
            if any(8*(a[i]+a[j])<=total for i,j in combinations(range(4,9),2)):
                continue
            good.append((total,list(a)))
    assert good==[(13,[2,2,2,2,1,1,1,1,1])]
    return dict(checked=checked,minimum=good[0][0],counts=good[0][1])

def rank4_joint_regression():
    # r=s+2=4; n=6, k=3, private zero set has size s=2.
    n,k,s,r=6,3,2,4
    full_private=(1<<n)-1
    subsets=list(combinations(range(n),k))
    width=n+r*len(subsets)
    rows=[0]
    blocks=[]
    for i,A in enumerate(subsets):
        start=n+r*i
        U=tuple(range(start,start+r))
        blocks.append(U)
        rows.extend(b<<start for b in range(1,(1<<r)-1))
        for J in combinations([y for y in range(n) if y not in A],s):
            rows.append(((1<<r)-1)<<start | (full_private ^ sum(1<<j for j in J)))
    full=(1<<len(rows))-1
    cols=[sum(1<<i for i,row in enumerate(rows) if row>>x&1) for x in range(width)]
    checked=0
    for size in range(s+1):
        for F in combinations(range(width),size):
            reduced=full
            for x in F:
                reduced &= ~cols[x]
            assert any(shatters(cols,U,reduced) for U in blocks)
            checked+=1
    reduced=full
    for x in range(s+1):
        reduced &= ~cols[x]
    assert all(not (cols[x]&reduced) for x in range(n))
    assert not any(shatters(cols,U,reduced) for U in blocks)
    assert shatters(cols,blocks[0][:-1],reduced)
    return dict(r=r,coordinates=width,rows=len(rows),checked_short_seeds=checked,
                exact_joint_drop_cost=s+1)

def build():
    return dict(slice=[slice_statistics(n) for n in (4,5,6)],multiset=minimum_multiset(),
                rank4=rank4_joint_regression())

def verify(cert):
    return cert==build()

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("--write",type=Path)
    args=p.parse_args()
    cert=build()
    if args.write:
        args.write.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(cert))
