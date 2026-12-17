#!/usr/bin/env python3
"""Exhaustive finite checks of the transport and step definitions on four vertices."""

from fractions import Fraction
from math import comb

n = 4
sets = range(1 << n)


def le(a, b):
    return not (a & ~b)


size = [bin(x).count("1") for x in sets]


def minimal(family):
    return [x for x in family if not any(y != x and le(y, x) for y in family)]


def cover_price(family, q):
    if not family:
        return Fraction(0)
    edges = tuple(sorted(family))
    cache = {}

    def search(remaining):
        if not remaining:
            return Fraction(0)
        if remaining in cache:
            return cache[remaining]
        edge = remaining[0]
        cache[remaining] = min(
            q ** size[test] + search(tuple(v for v in remaining if not le(test, v)))
            for test in range(1, edge + 1)
            if le(test, edge)
        )
        return cache[remaining]

    return search(edges)


# An entry in the left table counts a pair (X,F), |X|=i, |F|=j.
# On the right the same monomial arises from a failing Y of size i+j
# with a j-element subset of its common intersection. All coefficients
# are integers. This simultaneously checks every positive a and z.
pairs = 0
zeros = 0
mins = 0
for mask in range(1 << (len(sets) - 1)):
    H = [x for x in range(1, len(sets)) if mask >> (x - 1) & 1]
    mat = [[0] * (n + 1) for _ in range(n + 1)]
    minimalH = minimal(H)
    legal = [not any(le(e, x) for e in H) for x in sets]
    for X in sets:
        if not legal[X]:
            common = X
            for e in H:
                if le(e, X):
                    common &= e
            for j in range(1, size[common] + 1):
                mat[size[X] - j][j] -= comb(size[common], j)
            zeros += common == 0
            continue
        residual = minimal(set(e & ~X for e in H))
        for F in residual:
            mat[size[X]][size[F]] += 1
            assert F and not (F & X)
            Y = X | F
            assert not legal[Y] and all(not le(e, Y) or le(F, e) for e in H)
            pairs += 1
        if minimalH == H:
            B = [f for f in residual if size[f] <= 2]
            for U in sets:
                if legal[X | U]:
                    assert not any(le(f, U) for f in B)
            for q in (Fraction(1, 32), Fraction(1, 3), Fraction(3, 4)):
                L = sum(q ** size[f] for f in residual if size[f] > 2)
                assert cover_price(H, q) <= cover_price(B, q) + L
                mins += 1
    assert not any(any(row) for row in mat)
print("Hypergraphs with no empty edge:", mask + 1)
print("Independent sets with a marked minimal difference:", pairs)
print("Non-independent sets with empty intersection:", zeros)
print("Exact price comparisons on antichains:", mins)
print(
    "PASS: polynomial coefficients of (2), direct correspondence and both inequalities in (3)."
)
