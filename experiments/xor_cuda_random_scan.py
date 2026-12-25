#!/usr/bin/env python3
"""Deterministic VC2 screening using the native CUDA tree-factor scanner.

The saved batch checker verifies each positive witness independently and
regenerates the target classes. A zero scan count is not an UNSAT proof.
"""
from __future__ import annotations
import argparse
import json
import random
import time
from pathlib import Path
from xor_factor_oracle import random_maximal_vc2, verify as verify_xor, vc_at_most
from xor_cuda_tree_scan import tree_factors, scan_native

def verify(batch):
    n,seed,count = (batch[x] for x in ("n","seed","count"))
    rng = random.Random(seed)
    if not 2<=n<=6 or count<=0 or len(batch["cases"])!=count:
        raise ValueError("invalid batch metadata")
    for case in batch["cases"]:
        rows=random_maximal_vc2(n,rng)
        if case["rows"] != rows:
            raise ValueError("random target mismatch")
        if case["status"]=="sat":
            verify_xor({"n":n,"rows":rows,"factors":case["factors"]})
        elif case["status"]!="unresolved":
            raise ValueError("unrecognized case status")
    return True

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--n",type=int,default=6)
    p.add_argument("--seed",type=int,default=20261225)
    p.add_argument("--count",type=int,default=128)
    p.add_argument("--native-exe",type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--verify",type=Path)
    args=p.parse_args()
    if args.verify:
        verify(json.loads(args.verify.read_text(encoding="utf-8")))
        print("verified batch targets and every positive witness")
        return
    if not args.native_exe or not args.output or not 2<=args.n<=6 or args.count<=0:
        p.error("positive count, n=2..6, native executable and output required")
    import numpy as np
    F=np.array(sorted(set(tree_factors(args.n))),dtype=np.int64)
    assert all(vc_at_most(f,args.n,1) for f in F)
    rng=random.Random(args.seed)
    cases=[]
    start=time.perf_counter()
    for z in range(args.count):
        rows=random_maximal_vc2(args.n,rng)
        res=scan_native(F,F,rows,args.n,args.native_exe)
        if res["matches"]:
            i,j=divmod(res["first_pair"],len(F))
            factors=[F[i].tolist(),F[j].tolist()]
            verify_xor({"n":args.n,"rows":rows,"factors":factors})
            case={"rows":rows,"status":"sat","factors":factors,"tree_match_count":res["matches"]}
        else:
            case={"rows":rows,"status":"unresolved"}
        cases.append(case)
        if (z+1)%16==0 or z+1==args.count:
            print(f"{z+1}/{args.count}: {sum(x['status']=='sat' for x in cases)} verified witnesses",flush=True)
    batch={"n":args.n,"seed":args.seed,"count":args.count,"cases":cases}
    verify(batch)
    args.output.write_text(json.dumps(batch,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"targets":len(cases),"sat":sum(x["status"]=="sat" for x in cases),
                      "unresolved":sum(x["status"]=="unresolved" for x in cases),
                      "pairs_per_target":len(F)**2,"seconds":time.perf_counter()-start}))

if __name__=="__main__":
    main()
