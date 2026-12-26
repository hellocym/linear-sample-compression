#!/usr/bin/env python3
"""Verify the complete saved finite certificate inventory without a solver."""
import json
from pathlib import Path
from shell_separation import verify_shell_separation
from zone_examples import verify_zone_examples
from exchange_examples import verify_exchange
from pentagon_rate import verify as verify_pentagon_rate
from trace_feasibility import verify_certificate
from trace_discrete_oracle import verify_unsat
from trace_list_oracle import verify as verify_lists
from proper_priority_oracle import verify as verify_proper
from trace_priority_separation import main as verify_priority_orders
from prior_density_oracle import verify as verify_prior
from xor_factor_oracle import verify as verify_xor
from same_xor_obstruction import verify as verify_same_xor
from xor_cuda_random_scan import verify as verify_xor_batch
from common_price_certificate import verify as verify_common_price
from weighted_tail_gap import verify as verify_weighted_tail_gap
from slice_multiset_certificate import verify as verify_slice_multiset
from shared_tail_oracle import verify as verify_shared_tail
from shared_tail_zero_unsat import verify as verify_shared_tail_zero

ROOT = Path(__file__).resolve().parent.parent / "audit" / "SC06" / "certificates"

CHECKS = {
    "pentagon-rate.json": verify_pentagon_rate,
    "weighted-tail-gap.json": verify_weighted_tail_gap,
    "slice-multiset-certificate.json": verify_slice_multiset,
    "shared-tail-onehot8-r0-B3.json": verify_shared_tail,
    "shared-tail-gap9-r1-B1.json": verify_shared_tail,
    "shared-tail-gap9-version-r1-B1.json": verify_shared_tail,
    "shared-tail-gap9-version-r1-B2.json": verify_shared_tail,
    "shared-tail-gap9-r1-B0-unsat.json": verify_shared_tail_zero,
    "common-price-multigate.json": verify_common_price,
    "xor-vc2-tree-batch-n6.json": verify_xor_batch,
    "xor-vc2-n6.json": verify_xor,
    "xor-vc2-n7.json": verify_xor,
    "xor-vc2-n8.json": verify_xor,
    "xor-vc2-distinct-gap.json": verify_xor,
    "xor-vc2-same-unsat.json": verify_same_xor,
    "stars-v3-budget1-certificate.json": verify_certificate,
    "thresholds-n4-budget1-certificate.json": verify_certificate,
    "discrete-hardclass-budget2-sat.json": verify_certificate,
    "priority-gap-exact-fit-certificate.json": verify_certificate,
    "discrete-n4-budget1-unsat.json": verify_unsat,
    "list-hardclass-budget1-cap2.json": verify_lists,
    "proper-plane-q2.json": verify_proper,
    "proper-plane-q3-best.json": verify_proper,
    "proper-plane-q3.json": verify_proper,
    "proper-sparse-vc2.json": verify_proper,
    "prior-clones-uniform-r1-B2.json": verify_prior,
    "prior-clones-version-r0-B2.json": verify_prior,
    "prior-clones-version-r1-B0.json": verify_prior,
    "prior-hard-free-r0-B2.json": verify_prior,
    "prior-hard-free-r1-B0.json": verify_prior,
    "prior-hard-free-r2-B0.json": verify_prior,
    "prior-hard-uniform-r0-B2.json": verify_prior,
    "prior-hard-uniform-r1-B2.json": verify_prior,
    "prior-hard-uniform-r2-B1.json": verify_prior,
    "prior-hard-version-r0-B2.json": verify_prior,
    "prior-hard-version-r1-B1.json": verify_prior,
    "prior-hard-version-r2-B0.json": verify_prior,
    "prior-stars-version-r1-B0.json": verify_prior,
}

def main():
    actual = {p.name for p in ROOT.glob("*.json")}
    if actual != set(CHECKS):
        raise RuntimeError(f"certificate inventory mismatch: {actual ^ set(CHECKS)}")
    for filename, checker in CHECKS.items():
        result = checker(json.loads((ROOT / filename).read_text(encoding="utf-8")))
        if result is False:
            raise RuntimeError(f"certificate failed: {filename}")
        print(f"Verified {filename}")
    verify_priority_orders(write_certificate=False)
    verify_shell_separation()
    verify_zone_examples()
    verify_exchange()
    print(f"Verified {len(CHECKS)} certificates and the fixed-priority exhaustive check")

if __name__ == "__main__":
    main()
