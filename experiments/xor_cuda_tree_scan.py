#!/usr/bin/env python3
"""Optional CUDA/NumPy scan of normalized tree-generated VC1 factor pairs.

All generated factors are checked for VC<=1. The scan reports exact
containment counts within this specific factor family; it does not claim
that the family is exhaustive for arbitrary factorization problems.
The CPU comparison uses an independent integer bitset implementation.
"""
from __future__ import annotations
import argparse
import heapq
import itertools
import json
import time
import subprocess
import tempfile
from pathlib import Path

def tree_factors(n):
    # Vertex 0 is the root; each incoming edge is labelled by its child.
    for seq in itertools.product(range(n+1), repeat=n-1):
        degree = [1]*(n+1)
        for x in seq:
            degree[x] += 1
        leaves = [x for x in range(n+1) if degree[x] == 1]
        heapq.heapify(leaves)
        adj = [[] for _ in range(n+1)]
        for x in seq:
            a = heapq.heappop(leaves)
            adj[a].append(x)
            adj[x].append(a)
            degree[x] -= 1
            if degree[x] == 1:
                heapq.heappush(leaves,x)
        a,b = leaves
        adj[a].append(b)
        adj[b].append(a)
        masks = [0]*(n+1)
        stack = [(0,-1)]
        while stack:
            x,parent = stack.pop()
            for y in adj[x]:
                if y != parent:
                    masks[y] = masks[x] ^ (1 << (y-1))
                    stack.append((y,x))
        yield tuple(sorted(masks))

def scan_cpu(left, all_factors, rows, n, chunk):
    import numpy as np
    target = np.uint64(sum(1 << int(x) for x in rows))
    count = 0
    for off in range(0,len(left),chunk):
        a = left[off:off+chunk]
        v = (a[:,None,:,None] ^ all_factors[None,:,None,:]).astype(np.uint64)
        cover = np.bitwise_or.reduce(np.left_shift(np.uint64(1),v).reshape(-1,(n+1)**2),axis=1)
        count += int(((cover & target) == target).sum())
    return count

def scan_cuda(left, all_factors, rows, n, chunk):
    import torch
    if not torch.cuda.is_available():
        raise RuntimeError("CUDA unavailable in installed PyTorch")
    T = torch.tensor(all_factors,device="cuda")
    L = torch.tensor(left,device="cuda")
    target = torch.tensor(rows,device="cuda")
    result = torch.zeros((),dtype=torch.int64,device="cuda")
    for a in L.split(chunk):
        v = (a[:,None,:,None] ^ T[None,:,None,:]).reshape(-1,(n+1)**2)
        cover = torch.zeros((v.shape[0],1<<n),dtype=torch.bool,device="cuda")
        cover.scatter_(1,v,True)
        result += cover[:,target].all(dim=1).sum()
    torch.cuda.synchronize()
    return int(result.item())

def scan_native(left, all_factors, rows, n, exe):
    import numpy as np
    target = sum(1 << int(x) for x in rows)
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "factors.bin"
        all_factors.astype(np.uint8).tofile(path)
        raw = subprocess.check_output([str(exe.resolve()),str(n),
            str(len(all_factors)),str(len(left)),format(target,"x"),str(path)],
            text=True)
    return json.loads(raw)

def main():
    import numpy as np
    from xor_factor_oracle import vc_at_most
    p = argparse.ArgumentParser()
    p.add_argument("certificate",type=Path)
    p.add_argument("--device", choices=("cpu","cuda","both","native","native-cpu","all"),default="both")
    p.add_argument("--native-exe",type=Path)
    p.add_argument("--chunk",type=int,default=32)
    p.add_argument("--left-limit",type=int)
    args = p.parse_args()
    data = json.loads(args.certificate.read_text(encoding="utf-8"))
    n,rows = data["n"],data["rows"]
    if not 2<=n<=6 or args.chunk<=0 or (args.left_limit is not None and args.left_limit<=0):
        raise ValueError("this implementation supports 2-6 coordinates and positive chunk size")
    if not rows or len(rows)!=len(set(rows)) or any(not 0<=r<2**n for r in rows):
        raise ValueError("invalid target rows")
    F = np.array(sorted(set(tree_factors(n))),dtype=np.int64)
    assert all(vc_at_most(f,n,1) for f in F)
    left = F if args.left_limit is None else F[:args.left_limit]
    if not len(left):
        raise ValueError("empty left family")
    info = {"coordinates":n,"factor_count":len(F),"left_factor_count":len(left),
            "ordered_pairs":len(left)*len(F)}
    for label,scanner in (("cuda",scan_cuda),("cpu",scan_cpu)):
        if args.device in (label,"both","all") or (label=="cpu" and args.device=="native-cpu"):
            t = time.perf_counter()
            info[label+"_matches"] = scanner(left,F,rows,n,args.chunk)
            info[label+"_seconds"] = time.perf_counter()-t
    if args.device in ("native","native-cpu","all"):
        if args.native_exe is None:
            p.error("--native-exe is required for the native scan")
        t = time.perf_counter()
        native = scan_native(left,F,rows,n,args.native_exe)
        info["native_matches"] = native["matches"]
        info["native_kernel_ms"] = native["kernel_ms"]
        info["native_seconds"] = time.perf_counter()-t
        if native["matches"]:
            from xor_factor_oracle import verify
            i,j = divmod(native["first_pair"],len(F))
            verify({"n":n,"rows":rows,"factors":[F[i].tolist(),F[j].tolist()]})
            info["native_witness_verified"] = True
    counts = [v for k,v in info.items() if k.endswith("_matches")]
    if len(counts)>1:
        assert len(set(counts))==1
        info["agreement"]=True
    print(json.dumps(info,indent=2))

if __name__ == "__main__":
    main()
