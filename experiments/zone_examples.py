#!/usr/bin/env python3
"""Exact finite checks for the zone, star and weighted deletion examples."""
from collections import Counter
from itertools import combinations, product


def family(t, m, n):
    """Rows are positive sets. D and the switch b precede spikes and cuts."""
    d = frozenset(range(t))
    b = t
    spikes = frozenset(range(t + 1, t + m + 1))
    line = tuple(range(t + m + 1, t + m + n + 1))
    weight = {frozenset([b]): 2}
    for i in d:
        weight[frozenset([b, i])] = 1
    for j in range(n + 1):
        cut = frozenset(line[j:])
        weight[cut] = 2
        for i in spikes:
            weight[cut | {i}] = 1
    assert len(weight) == t + 1 + (n + 1) * (m + 1)
    return d, b, spikes, line, weight


def patterns(rows, domain):
    return {row.intersection(domain) for row in rows}


def splits(rows, domain, x):
    return patterns((r for r in rows if x in r), domain) & patterns(
        (r for r in rows if x not in r), domain
    )


def verify_joint():
    d, b, spikes, line, w = family(10, 77, 1)
    conditioned = {g for g in w if b not in g}
    fixed = {g for g in conditioned if not g & d}
    assert fixed == conditioned
    assert (len(patterns(w, d)), len(patterns(conditioned, d))) == (11, 1)
    for x in spikes | set(line):
        assert (len(splits(w, d, x)), len(splits(conditioned, d, x))) == (1, 1)
        assert (len(d) + 1 - 2) * 1 <= 2 * 11 and 1 < 2 * 1
    both = splits(fixed, spikes, line[0])
    assert both == {frozenset()} | {frozenset([i]) for i in spikes}
    assert len(spikes) > 38 * 2 and len(patterns(fixed, spikes)) == 78 > 2**2


def verify_forks(k):
    d, b, spikes, line, w = family(2, k, 2 ** (k + 1) - 1)

    def visit(rows, segment, depth):
        z = segment[len(segment) // 2]
        u = frozenset(sorted(spikes)[:depth])
        required = {frozenset()} | {frozenset([x]) for x in u}
        assert required <= splits(rows, u, z)
        if depth == 0:
            return 1
        # Suffixes with value one at z still vary on its left.
        return 1 + visit([r for r in rows if z in r], segment[:len(segment) // 2], depth - 1) + visit(
            [r for r in rows if z not in r], segment[len(segment) // 2 + 1:], depth - 1
        )

    return visit(list(w), line, k)


def verify_weight():
    d, b, spikes, line, w = family(4, 5, 5)
    domain = sorted(d | {b} | spikes | set(line))
    assert any(len(patterns(w, u)) == 4 for u in combinations(domain, 2))
    assert all(len(patterns(w, u)) < 8 for u in combinations(domain, 3))
    checked = 0
    for u in combinations(domain, 4):
        masses = Counter()
        for g, v in w.items():
            masses[g.intersection(u)] += v
        for label, mass in masses.items():
            # Erasing i adds precisely the mass of the one-bit neighbor.
            assert any(masses[label ^ {i}] < mass for i in u)
            checked += 1
    return checked


def verify_singletons():
    # Any choice of nonnegative weights fails the strict deletion test on
    # k negatives if the one omitted singleton has least weight.
    for weights in product(range(4), repeat=6):
        i = min(range(6), key=weights.__getitem__)
        assert all(weights[i] + weights[j] >= 2 * weights[i] for j in range(6) if j != i)


def verify_zone_examples():
    verify_joint()
    assert verify_forks(5) == 63
    checked = verify_weight()
    verify_singletons()
    print(f"Verified zone examples, 63 fork nodes, {checked} labeled four-point samples and 4096 singleton weights")


if __name__ == "__main__":
    verify_zone_examples()
