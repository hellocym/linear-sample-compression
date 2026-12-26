"""Rational certificates for the pentagon's two asymptotic compression rates.

Default: check the recorded witnesses using only the standard library.
--search: regenerate witnesses on stdout using SciPy and rational elimination.
The passage from the finite optimization problem to powers is a paper proof
in docs/SC06PowerRate.md. The verifier checks the finite inequalities only.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import comb
from pathlib import Path
import sys

H = [3, 6, 11, 12, 13, 17, 21, 22, 24, 26]
A = [(d, s) for d in range(32) for s in sorted({h & d for h in H})]
G = list(product(range(1, 5), range(5)))
FILE = Path(__file__).resolve().parents[1] / "audit/SC06/certificates/pentagon-rate.json"


def transform(t, a, b):
    """Affine map i -> a*i+b modulo 5, complementing labels for a=2,3."""
    d, s = t
    if a in (2, 3):
        s ^= d

    def permute(mask):
        return sum(1 << ((a*i+b) % 5) for i in range(5) if mask >> i & 1)
    return permute(d), permute(s)


def orbit(t):
    return sorted({transform(t, *g) for g in G})


O = [orbit(t) for t in A if t == orbit(t)[0]]
L = [len(o) for o in O]


def fits(t, h):
    return h & t[0] == t[1]


def incl(t, s):
    return t[0] & s[0] == t[0] and fits(t, s[1])


def cost(i):
    return O[i][0][0].bit_count()


def capacity(i, left, right):
    """Degree-five Bernstein coefficients of the monomials on [left,right]."""
    return [sum(comb(i, j) * comb(5-i, k-j) * right**j * left**(k-j)
                for j in range(k+1)) / F(comb(5, k)) for k in range(6)]


# Knots in hundredths, central interval, exponent for the exterior,
# dual weights per sample by orbit, polynomial, evaluation point, lower digits.
CASES = {
    "ordinary": (
        [0, 7, 11, 12, 15, 18, 30, 55], (12, 15), F(2, 3),
        {4: 2, 5: 2, 6: 2, 7: 2, 8: 1, 10: 1, 11: 1},
        [F(1, 8), F(3, 4), F(29, 16), F(11, 8), F(1, 4), F(0)],
        F(133, 1000), 66748,
    ),
    "proper": (
        [0, 10, 50, 60], (10, 50), F(7, 10),
        {4: 1, 6: 1},
        [F(2, 15), F(2, 3), F(4, 3), F(2, 3), F(0), F(0)],
        F(172, 1000), 70159,
    ),
}


def check_dual(outputs, weights, polynomial):
    """Bound every deterministic decoder, including nonsymmetric decoders."""
    raw = {s: weights.get(i, 0) for i, group in enumerate(O) for s in group}
    total = sum(raw.values())
    assert total > 0 and min(raw.values()) >= 0
    bound = [F(0)] * 6
    for t in A:
        rows = [s for s in A if incl(t, s)]
        best = max(sum(raw[s] for s in rows if fits(s, h)) for h in outputs)
        bound[t[0].bit_count()] += F(best, total)
    assert bound == polynomial


def check_control(outputs, vector, w):
    """Expand every orbit and check the individual key and sample constraints."""
    mass = defaultdict(F)
    cover = defaultdict(F)
    for j, h, amount in vector:
        assert 0 <= j < len(O) and h in outputs and F(amount) >= 0
        share = F(amount) / len(G)
        for g in G:
            t = transform(O[j][0], *g)
            f = transform((31, h), *g)[1]
            assert t in A and f in outputs and fits(t, f)
            mass[t] += share
            for s in A:
                if incl(t, s) and fits(s, f):
                    cover[s] += share
    assert all(mass[t] == w[t[0].bit_count()] for t in A)
    return min(cover[s] for s in A)


def bracket(poly, t, digits):
    """Compare B(t) with t^lo and its tangent with z^hi, by integers."""
    lo, hi = F(digits, 100000), F(digits + 1, 100000)
    value = sum(x * t**i for i, x in enumerate(poly))
    p, q = lo.numerator, lo.denominator
    assert value.numerator**q * t.denominator**p < value.denominator**q * t.numerator**p
    slope = sum(i*x*t**(i-1) for i, x in enumerate(poly) if i)
    a, b = (value-slope*t)/(1-hi), slope/hi
    assert a > 0 and b > 0
    p, q = hi.numerator, hi.denominator
    assert (a.numerator**(q-p) * b.numerator**p >
            a.denominator**(q-p) * b.denominator**p)


def finite_power():
    """Uniform proper decoding, 60 copies. No asymptotic theorem is needed."""
    n, k = 60, 54
    # 60 times a coefficientwise lower bound on the success polynomial.
    rules = [(60,), (30, 60), (12, 48, 60), (6, 36, 70, 60)]
    count = {s: sum(fits(s, h) for h in H) for s in A}
    for s in A:
        poly = [F(0)]*6
        for t in A:
            if incl(t, s):
                poly[t[0].bit_count()] += F(count[s], count[t])
        assert all(60*poly[i] >= a for i, a in enumerate(rules[min(3, s[0].bit_count())]))

    # Start with n empty blocks and replace each by one nonempty block.
    # Every not-yet-processed empty block provides another factor of 60.
    def replace(row, group):
        coefficients = rules[group]
        total = [0]*(k+1)
        for i, a in enumerate(coefficients):
            for j in range(k+1-i):
                total[j+i] += a*row[j]
        assert all(x % 60 == 0 for x in total)
        return [x//60 for x in total]

    scale = 60**n
    first = [scale]+[0]*k
    worst = None
    for i in range(n+1):
        second = first
        for j in range(n-i+1):
            third = second
            for m in range(n-i-j+1):
                if i+2*j+5*m > k:
                    candidate = (sum(third), i, j, m)
                    if worst is None or candidate < worst:
                        worst = candidate
                if i+j+m < n:
                    third = replace(third, 3)
            if i+j < n:
                second = replace(second, 2)
        if i < n:
            first = replace(first, 1)
    assert worst[1:] == (0, 0, 60)
    assert worst[0] > 897*scale
    assert 897 > 6*n and F(5, 2)**6 > len(A)


def verify(data):
    if not __debug__:
        raise RuntimeError("Run without -O so all exact checks are enabled")
    assert len(A) == 176 and len(O) == 14 and sorted(sum(O, [])) == A
    assert set(data) == set(CASES)
    for name, (knots, middle, r, weights, poly, t, digits) in CASES.items():
        outputs = H if name == "proper" else range(32)
        assert knots[0] == 0 and all(x < y for x, y in zip(knots, knots[1:]))
        assert middle in list(zip(knots, knots[1:]))
        assert r < F(digits, 100000) < 1
        assert F(middle[0], 100) < t < F(middle[1], 100)
        check_dual(outputs, weights, poly)
        bracket(poly, t, digits)
        assert len(data[name]) == 6*(len(knots)-1)
        for j, (x, y) in enumerate(zip(knots, knots[1:])):
            left, right = F(x, 100), F(y, 100)
            mid = (left+right)/2
            for i in range(6):
                w = capacity(i, left, right)
                value = check_control(outputs, data[name][6*j+i], w)
                if (x, y) == middle:
                    assert value == sum(a*b for a, b in zip(w, poly))
                else:
                    # Tangent to z^r at mid. Both sides are nonnegative.
                    assert value**r.denominator >= (
                        mid**r.numerator * (1-r+r*w[1]/mid)**r.denominator)
        assert value == 1  # C(z) is nondecreasing after the last endpoint.
    finite_power()
    print("Verified two pentagon rate bounds, 60 controls, two duals and the 60-copy estimate")
    return True


def profiles(outputs):
    """Distinct incidence vectors for a fixed key-orbit representative."""
    result = []
    for j, keys in enumerate(O):
        t = keys[0]
        seen = set()
        for h in outputs:
            if fits(t, h):
                v = tuple(sum(incl(t, s) and fits(s, h) for s in group) for group in O)
                if v not in seen:
                    result.append((j, h, v))
                    seen.add(v)
    return result


def find_control(columns, w):
    import numpy as np
    from scipy.optimize import linprog

    incidence = np.array([v for j, h, v in columns], dtype=float).T
    keys = np.array([[i == j for j, h, v in columns] for i in range(len(O))], dtype=float)
    target = [size*w[cost(i)] for i, size in enumerate(L)]
    optimum = linprog(
        [0]*len(columns)+[-1],
        np.c_[-incidence, L], np.zeros(len(O)),
        np.c_[keys, np.zeros(len(O))], list(map(float, target)),
    )
    if not optimum.success:
        raise RuntimeError(optimum.message)
    active = [i for i, y in enumerate(optimum.x[:-1]) if y > 1e-9]
    tight = [i for i, y in enumerate(optimum.slack) if abs(y) < 1e-9]

    # Only the support is borrowed from the numerical result.
    rows = [
        [F(int(columns[j][0] == i)) for j in active] + [F(0), target[i]]
        for i in range(len(O))
    ]
    for i in tight:
        rows.append([F(columns[j][2][i]) for j in active] + [F(-L[i]), F(0)])
    for c in range(len(active)+1):
        p = next(i for i in range(c, len(rows)) if rows[i][c])
        rows[p], rows[c] = rows[c], rows[p]
        rows[c] = [v/rows[c][c] for v in rows[c]]
        for i, row in enumerate(rows):
            if i != c and row[c]:
                rows[i] = [x-row[c]*y for x, y in zip(row, rows[c])]
    assert all(not any(row) for row in rows[len(active)+1:])
    return [[columns[j][0], columns[j][1], str(rows[i][-1])] for i, j in enumerate(active)]


def search():
    data = {}
    for name, (knots, *_) in CASES.items():
        columns = profiles(H if name == "proper" else range(32))
        data[name] = [
            find_control(columns, capacity(i, F(x, 100), F(y, 100)))
            for x, y in zip(knots, knots[1:]) for i in range(6)
        ]
    return data


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        print(json.dumps(search(), separators=(",", ":")))
    else:
        verify(json.loads(FILE.read_text(encoding="utf-8")))
