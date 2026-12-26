#!/usr/bin/env python3
"""Exact finite checks for the priority gap and the recursive block."""
from itertools import combinations, product


def rotate(v, j):
    return ((v << j) | (v >> (5 - j))) & 31


def pentagon():
    rows = {rotate(v, i) for v in (3, 26) for i in range(5)}
    assert len(rows) == 10
    traces = {mask: {r & mask for r in rows} for mask in range(32)}
    assert max(m.bit_count() for m, t in traces.items() if len(t) == 2**m.bit_count()) == 2
    # Nonempty family after deleting all states with no legal move.
    def core(k):
        pool = {(d, v) for d, ts in traces.items() if d.bit_count() == k for v in ts}
        def movable(d, v):
            for x in (1, 2, 4, 8, 16):
                if d & x or not {v, v | x} <= traces[d | x]:
                    continue
                if all(((d ^ p) | x, (v & ~p) | b) in pool
                       for p in (1, 2, 4, 8, 16) if d & p for b in (0, x)):
                    return True
            return False
        while True:
            keep = {s for s in pool if movable(*s)}
            if keep == pool:
                return len(pool)
            pool = keep
    assert [core(i) for i in (2, 3)] == [40, 0]
    # Every short key is usable on four or five one-coordinate deletions.
    # Heredity and exact capacity force the corresponding global row.
    menus = []
    for i in range(5):
        m = 31 ^ (1 << i)
        menu = {None} | {(x, y) for x in range(5) if i != x for y in (0, 1)}
        assert len(traces[m]) == len(menu) == 9
        menus.append((m, menu))
    keys = set.union(*(menu for _, menu in menus))
    assert len(keys) == 11 > len(rows)
    for key in keys:
        assert {r for r in range(32) if all(key not in menu or (r & m) in traces[m]
                                          for m, menu in menus)} == rows
        assert all(any({key, other} <= menu for _, menu in menus) for other in keys)
    # Extend two retained labels by the rotation-equivariant table.
    decoder = {}
    for d, table in ((1, (12, 6, 13, 3)), (2, (24, 6, 17, 13))):
        for i in range(5):
            for a, b in product(range(2), repeat=2):
                m, v = rotate(1 | (1 << d), i), rotate(a | (b << d), i)
                r = rotate(table[2 * a + b], i)
                assert (m, v) not in decoder and r in rows and (r & m) == v
                decoder[m, v] = r
    assert len(decoder) == 40
    total = 0
    for d, ts in traces.items():
        for v in ts:
            assert d.bit_count() < 2 or any(
                (d & m) == m and (v & m) == label and (r & d) == v
                for (m, label), r in decoder.items()
            )
            total += 1
    assert total == 176
    return total


def block(n):
    # Groups consist of two rows each. Port 0 excludes the indexed pair.
    # Ports 1 and 2 keep one member of that pair and exclude the center.
    slots = [None] + list(product(range(n), range(2)))
    cols = list(product(range(n), range(6)))
    def bit(u, h, i, p):
        g, j = u if u is not None else (-1, -1)
        if p == 0:
            return g != i
        if p in (1, 2):
            return g >= 0 and (g != i or j == p - 1)
        if p in (3, 4):
            return p - 3 if g < 0 else h if g == i and j == p - 3 else j
        return h if g < 0 else j
    rows = {(v, h): tuple(int(bit(v, h, i, p)) for i, p in cols)
            for v in slots for h in range(2)}
    for i, j, k in combinations(range(len(cols)), 3):
        assert len({(r[i], r[j], r[k]) for r in rows.values()} | {(0, 0, 0)}) < 8
    for p in range(len(cols)):
        assert any(all(min(sum(r[p] == a and r[q] == b for r in rows.values())
                           for b in (0, 1)) <= 3 for q in range(len(cols))) for a in (0, 1))
    for v in slots:
        tests = [cols.index((i, v[1] + 1 if v is not None and v[0] == i else 0)) for i in range(n)]
        x = cols.index((v[0], 3 + v[1]) if v is not None else (0, 5))
        assert all(all(r[i] for i in tests) == (u == v) for (u, _), r in rows.items())
        assert all(rows[v, b][x] == b for b in (0, 1))
        for i in tests:
            for b in (0, 1):
                assert any(u != v and all(rows[u, h][x] == b and
                                           all(rows[u, h][j] for j in tests if i != j)
                                           for h in (0, 1)) for u in slots)


def verify_exchange():
    total = pentagon()
    for n in (1, 2, 3, 4, 7, 10):
        block(n)
    print(f"Verified all {total} pentagon samples, priority budgets 2 and 3, and six block sizes")


if __name__ == "__main__":
    verify_exchange()
