#!/usr/bin/env python3
"""Independent finite UNSAT tree for exact (radius-zero) shared prior."""
import json
from pathlib import Path
from shared_tail_oracle import rows_case
from trace_feasibility import samples,seeds,keystr

def core_for(rows,n,r):
    import z3
    all_s=samples(rows,n)
    keys=sorted({k for s in all_s for k in seeds(s,r)})
    V={k:z3.Int("k_"+keystr(k).replace(":","_")) for k in keys}
    solver=z3.Solver()
    solver.add(*(z3.And(v>=0,v<len(rows)) for v in V.values()))
    flags=[]
    for j,(m,l) in enumerate(all_s):
        fit=[i for i,h in enumerate(rows) if h&m==l]
        flag=z3.Bool(f"s{j}")
        flags.append(flag)
        solver.add(z3.Implies(flag,z3.Or([V[k]==i for k in seeds((m,l),r) for i in fit])))
    assert solver.check(*flags)==z3.unsat
    core=list(solver.unsat_core())
    # deletion-minimize using assumption literals
    for f in core[:]:
        other=[g for g in core if not z3.eq(g,f)]
        if solver.check(*other)==z3.unsat:
            core=other
    return keys,[all_s[int(str(f)[1:])] for f in core]

def clauses(rows,keys,core,r):
    kindex={k:j for j,k in enumerate(keys)}
    return [[(kindex[k],sum(1<<i for i,h in enumerate(rows) if h&s[0]==s[1]))
             for k in seeds(s,r)] for s in core]

def tree_for(C,N,nkeys):
    nodes=[]
    memo={}
    def dfs(dom):
        if dom in memo:
            return memo[dom]
        best=None
        for ci,cl in enumerate(C):
            if any(dom[k]&~a==0 for k,a in cl):
                continue
            live=[(k,a) for k,a in cl if dom[k]&a]
            if not live:
                j=len(nodes);nodes.append({"clause":ci,"children":[]});memo[dom]=j
                return j
            if best is None or len(live)<len(best[1]):
                best=ci,live
        if best is None:
            raise AssertionError("SAT leaf")
        ci,live=best
        children=[]
        for k,a in live:
            new=list(dom);new[k]&=a
            children.append([k,dfs(tuple(new))])
        j=len(nodes);nodes.append({"clause":ci,"children":children});memo[dom]=j
        return j
    root=dfs(((1<<N)-1,)*nkeys)
    return root,nodes

def build():
    n,rows=rows_case("gap9");r=1
    keys,core=core_for(rows,n,r)
    C=clauses(rows,keys,core,r)
    root,nodes=tree_for(C,len(rows),len(keys))
    cert={"kind":"zero-tail-unsat-tree-v1","n":n,"rows":rows,"r":r,
          "keys":keys,"core":core,"root":root,"nodes":nodes}
    verify(cert)
    return cert

def verify(cert):
    n,rows,r=cert["n"],cert["rows"],cert["r"]
    assert n==9 and r==1 and rows==rows_case("gap9")[1]
    keys=[tuple(k) for k in cert["keys"]]
    core=[tuple(s) for s in cert["core"]]
    assert len(set(keys))==len(keys) and len(set(core))==len(core)
    # Reconstruct eligible keys / fitting rows directly from bit relations.
    expected={(m,l) for m in range(1<<n) if m.bit_count()<=r
              for l in {h&m for h in rows}}
    assert set(keys)==expected
    C=[]
    for mask,lab in core:
        assert 0<=mask<1<<n and lab&mask==lab
        allowed=sum(1<<i for i,h in enumerate(rows) if h&mask==lab)
        assert allowed
        C.append({i:allowed for i,(k,y) in enumerate(keys) if k&mask==k and y==lab&k})
    nodes=cert["nodes"]
    visited=set()
    def check(j,dom):
        assert 0<=j<len(nodes) and all(dom)
        state=(j,dom)
        if state in visited:return
        visited.add(state)
        node=nodes[j]
        ci=node["clause"]
        assert 0<=ci<len(C)
        live={k:a for k,a in C[ci].items() if dom[k]&a}
        children={k:t for k,t in node["children"]}
        assert len(children)==len(node["children"]) and set(children)==set(live)
        for k,a in live.items():
            new=list(dom);new[k]&=a
            assert children[k]<j and new[k] and new[k]!=dom[k]
            check(children[k],tuple(new))
    check(cert["root"],((1<<len(rows))-1,)*len(keys))
    return True

if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument("--output",type=Path);a=ap.parse_args()
    cert=build()
    print(json.dumps(dict(core=len(cert["core"]),nodes=len(cert["nodes"]))))
    if a.output:a.output.write_text(json.dumps(cert,indent=2)+"\n",encoding="utf-8")
