#!/usr/bin/env python3
"""Exact finite obstruction to affine self-XOR coverage by a VC<=1 class.
The finite checker proves the clique condition; Sauer's bound then implies
noncontainment by the cardinality argument documented in the research note.
"""
from itertools import combinations
from xor_factor_oracle import vc_at_most
import json
from pathlib import Path

def verify(cert):
    n, rows = cert["n"], cert["rows"]
    if n != 5 or len(rows) != 16 or len(set(rows)) != 16:
        raise ValueError("expected sixteen distinct rows on five coordinates")
    if any(not isinstance(x, int) or not 0 <= x < 2**n for x in rows):
        raise ValueError("invalid row")
    if not vc_at_most(rows,n,2):
        raise ValueError("VC > 2")
    H = set(rows)
    for b in H:
        D = {x ^ b for x in H}
        for T in combinations(sorted(D - {0}), 5):
            if all(x ^ y in D for x,y in combinations(T,2)):
                raise ValueError(f"five-clique at shift {b}")
    return True

if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument("certificate",type=Path)
    a = p.parse_args()
    verify(json.loads(a.certificate.read_text(encoding="utf-8")))
    print("Verified: all sixteen shifts have no five-clique.")
