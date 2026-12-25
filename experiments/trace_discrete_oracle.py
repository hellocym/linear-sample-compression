#!/usr/bin/env python3
"""Exact Boolean oracle for selectable weak-trace seeds of size at most 2.

The small-pool characterization gives an exact discrete model: a pool of
at most four rows has a 3/4 pointwise law iff it has a fitting row, or it
has four rows with pairwise disjoint sample errors. This file uses Z3
integer/Boolean constraints for quick search and an independent finite
branching proof-tree checker for an UNSAT claim. A SAT certificate is
checked by the existing exact rational checker.
"""
from __future__ import annotations
import argparse
import itertools
import json
import random
from pathlib import Path
from trace_feasibility import samples, seeds, cells, keystr, vc_dimension, verify_certificate

def irredundant(rows, n):
    return len({tuple((h >> i) & 1 for h in rows) for i in range(n)}) == n

def problem(rows, n, budget):
    if not 0 <= budget <= 2 or not rows or len(set(rows)) != len(rows):
        raise ValueError("budget must be 0..2 and rows must be nonempty/distinct")
    if any(h < 0 or h >= 1 << n for h in rows):
        raise ValueError("row out of range")
    ss = samples(rows, n)
    kk = sorted({k for s in ss for k in seeds(s, budget)})
    domains = []
    keyvars = {}
    rowvar = {}
    for k in kk:
        vv = []
        for cell in cells(rows, k):
            vid = len(domains)
            domains.append(tuple(cell))
            vv.append(vid)
            for h in cell:
                rowvar[k, h] = vid
        keyvars[k] = tuple(vv)
    constraints = []
    for s in ss:
        mask, label = s
        terms = set()
        for k in seeds(s, budget):
            # Any exact representative yields a singleton law.
            for h, row in enumerate(rows):
                if (row ^ label) & mask == 0:
                    terms.add(((rowvar[k,h], h),))
            # With four representatives the non-exact option is four
            # disjoint errors. A zero-error row was covered above.
            vv = keyvars[k]
            if len(vv) == 4:
                for hh in itertools.product(*(domains[v] for v in vv)):
                    errs = [(rows[h] ^ label) & mask for h in hh]
                    if not all(errs):
                        continue
                    if any(a & b for a,b in itertools.combinations(errs,2)):
                        continue
                    terms.add(tuple(zip(vv,hh)))
        constraints.append(tuple(sorted(terms)))
    return ss, kk, domains, keyvars, rowvar, constraints

def solve_z3(rows, n, budget, timeout_ms=5000, fixed_first=False):
    import z3
    ss,kk,domains,kv,rv,cs = problem(rows,n,budget)
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    vv = [z3.Int(f"r{i}") for i in range(len(domains))]
    for v, D in zip(vv, domains):
        solver.add(v == D[0] if fixed_first else z3.Or(*(v == h for h in D)))
    for terms in cs:
        solver.add(z3.Or(*(z3.And(*(vv[v] == h for v,h in term)) for term in terms)))
    ans=solver.check()
    if ans == z3.sat:
        model=solver.model()
        return "sat",[model.eval(v).as_long() for v in vv]
    return str(ans),None

def sat_certificate(rows,n,budget,assignment):
    ss,kk,domains,kv,rv,cs = problem(rows,n,budget)
    if len(assignment)!=len(domains) or any(x not in D for x,D in zip(assignment,domains)):
        raise ValueError("invalid assignment")
    reps={keystr(k):[assignment[v] for v in kv[k]] for k in kk}
    solutions={}
    for s,terms in zip(ss,cs):
        mask,label=s
        term=next((t for t in terms if all(assignment[v]==h for v,h in t)),None)
        if term is None:
            raise ValueError(f"unsatisfied sample {s}")
        wins=[h for _,h in term]
        k=next(k for k in seeds(s,budget)
               if all(rv[k,h]==v for v,h in term))
        weights=[[h,1,len(wins)] for h in wins]
        solutions[keystr(s)]={"key":list(k),"weights":weights}
    cert={"n":n,"rows":rows,"budget":budget,"representatives":reps,"solutions":solutions}
    verify_certificate(cert)
    return cert

def viable(term, partial):
    return all(v not in partial or partial[v]==h for v,h in term)

def complete(term, partial):
    return all(partial.get(v)==h for v,h in term)

def branching_certificate(rows,n,budget,node_limit=200000):
    """Return a finite case split over all viable terms of one sample.
    Every UNSAT leaf contains a sample with zero viable terms. The verifier
    reconstructs the full CSP and checks every branch without Z3.
    """
    ss,kk,domains,kv,rv,cs=problem(rows,n,budget)
    nodes=0
    def visit(partial):
        nonlocal nodes
        nodes += 1
        if nodes > node_limit:
            raise TimeoutError("proof tree node limit")
        best=None
        for i,terms in enumerate(cs):
            if any(complete(t,partial) for t in terms):
                continue
            poss=[t for t in terms if viable(t,partial)]
            if not poss:
                return {"sample":i,"children":[]}
            if best is None or len(poss)<len(best[1]):
                best=(i,poss)
        if best is None:
            raise ValueError("found satisfying assignment; no UNSAT certificate")
        i,poss=best
        children=[]
        for term in poss:
            nxt=dict(partial); nxt.update(term)
            children.append(visit(nxt))
        return {"sample":i,"children":children}
    tree=visit({})
    return {"kind":"small-pool-unsat-v1","n":n,"rows":rows,"budget":budget,
            "nodes":nodes,"tree":tree}

def verify_unsat(cert):
    rows,n,budget=cert["rows"],cert["n"],cert["budget"]
    ss,kk,domains,kv,rv,cs=problem(rows,n,budget)
    nodes=0
    def check(tree,partial):
        nonlocal nodes
        nodes+=1
        i=tree["sample"]
        if not isinstance(i,int) or not 0<=i<len(cs):
            raise ValueError("invalid sample index")
        poss=[t for t in cs[i] if viable(t,partial)]
        if len(poss)!=len(tree["children"]):
            raise ValueError("branch coverage mismatch")
        for term,child in zip(poss,tree["children"]):
            if complete(term,partial):
                raise ValueError("branch makes no progress")
            nxt=dict(partial); nxt.update(term)
            check(child,nxt)
    check(cert["tree"],{})
    if nodes!=cert["nodes"]:
        raise ValueError("node count mismatch")
    return True

def search(n, budget, max_vc, count, seed, fixed_first=False):
    R=random.Random(seed)
    total=1<<n
    if total<=8:
        classes=[list(i for i in range(total) if mask>>i&1)
                 for mask in range(1,1<<total)]
        classes.sort(key=lambda a:(len(a),a))
    else:
        classes=[]
        # Sample random VC-bounded classes, then curated downward-closed classes.
        classes.append([i for i in range(total) if i.bit_count()<=max_vc])
        for _ in range(count):
            size=R.randint(3,min(total,1+n+n*(n-1)//2))
            classes.append(sorted(R.sample(range(total),size)))
        classes.sort(key=lambda a:(len(a),a))
    tested=0; skipped=0; sats=0; unknown=0
    for rows in classes:
        d=vc_dimension(rows,n)
        if d>max_vc or d==0 or not irredundant(rows,n):
            skipped+=1; continue
        if tested>=count:
            break
        ans,model=solve_z3(rows,n,budget,timeout_ms=10000,fixed_first=fixed_first)
        tested+=1
        if ans=="unsat":
            return {"n":n,"rows":rows,"vc":d,"budget":budget,
                    "tested":tested,"skipped":skipped,"sat":sats,"unknown":unknown,
                    "fixed_first":fixed_first,"status":"unsat"}
        if ans=="sat":
            sat_certificate(rows,n,budget,model)
            sats+=1
        else:
            unknown+=1
    return {"n":n,"budget":budget,"tested":tested,"skipped":skipped,"sat":sats,
            "unknown":unknown,"fixed_first":fixed_first,"status":"no-obstruction-found"}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--n",type=int,default=3)
    p.add_argument("--rows",help="comma-separated decimal bitmask rows")
    p.add_argument("--budget",type=int,default=1)
    p.add_argument("--search",action="store_true")
    p.add_argument("--count",type=int,default=100)
    p.add_argument("--max-vc",type=int,default=2)
    p.add_argument("--seed",type=int,default=20261225)
    p.add_argument("--fixed-first",action="store_true")
    p.add_argument("--proof",type=Path)
    p.add_argument("--verify",type=Path)
    p.add_argument("--node-limit",type=int,default=200000)
    a=p.parse_args()
    if a.verify:
        cert=json.loads(a.verify.read_text())
        (verify_unsat if cert.get("kind")=="small-pool-unsat-v1" else verify_certificate)(cert)
        print("Independent exact certificate verified.")
        return
    if a.search:
        report=search(a.n,a.budget,a.max_vc,a.count,a.seed,a.fixed_first)
        print(json.dumps(report,indent=2),flush=True)
        if report["status"]!="unsat":
            return
        rows=report["rows"]
    else:
        rows=[int(x) for x in a.rows.split(",")]
        ans,assignment=solve_z3(rows,a.n,a.budget,fixed_first=a.fixed_first)
        print(json.dumps({"n":a.n,"rows":rows,"vc":vc_dimension(rows,a.n),"budget":a.budget,"status":ans,"fixed_first":a.fixed_first},indent=2),flush=True)
        if ans=="sat":
            cert=sat_certificate(rows,a.n,a.budget,assignment)
            if a.proof:
                a.proof.write_text(json.dumps(cert,indent=2)+"\n")
            print("Independent exact rational certificate verified.")
            return
        if ans!="unsat":
            return
    if a.proof and not a.fixed_first:
        cert=branching_certificate(rows,a.n,a.budget,a.node_limit)
        verify_unsat(cert)
        a.proof.write_text(json.dumps(cert,indent=2)+"\n")
        print(f"Independent exact UNSAT tree verified: {cert['nodes']} nodes.")

if __name__=="__main__":
    main()

