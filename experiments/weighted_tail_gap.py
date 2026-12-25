#!/usr/bin/env python3
"""Exact integer verification of a uniform-subset vs arbitrary-weight tail gap."""
import json
from pathlib import Path

def verify(cert):
    n,rows,w = cert["n"],cert["error_masks"],cert["weights"]
    if n!=9 or len(rows)!=14 or len(set(rows))!=14 or len(w)!=n or any(x<=0 for x in w):
        raise ValueError("bad instance")
    if any(not 0<r<2**n or r.bit_count()>2 for r in rows):
        raise ValueError("bad error mask")
    if sum(w)!=500:
        raise ValueError("bad weight sum")
    for mask in range(1<<n):
        if not any(8*(mask&r).bit_count()<=mask.bit_count() for r in rows):
            raise ValueError(f"uniform subset failed: {mask}")
    for r in rows:
        if 8*sum(w[i] for i in range(n) if (r>>i)&1)<=sum(w):
            raise ValueError("weighted tail was nonempty")
    return True

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("file",type=Path)
    args=p.parse_args()
    verify(json.loads(args.file.read_text(encoding="utf-8")))
    print("Verified 512 uniform subsets and empty nonuniform tail")
