"""Integer checks of the variational score on every downset on five points."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache

import queries
from queries import antichains, bits, legal, size, subsets

U = 31
points = tuple(range(32))
A = [0] + sorted(sum(1 << y for y in legal(U, H)) for H in antichains(U))
assert len(set(A)) == len(A) == 7581

# A mask represents a downset on U. The bit at index x indicates membership of x.
members = {b: tuple(x for x in points if b >> x & 1) for b in A}
larger = [sum(1 << y for y in points if x != y and x & y == x) for x in points]


@lru_cache(None)
def force(b, x):
    return sum(1 << y for y in points if (b >> (x | y)) & 1)


def sums(a, b):
    return {m: sum(a ** size(x) * b ** (5 - size(x)) for x in members[m]) for m in A}


def optimum(low, high):
    # Every proper sub-downset can be reached by removing a maximal member first.
    raw = {m: Fraction(high[m], low[m]) if m else Fraction(0) for m in A}
    value = {}
    best = {}
    for m in A:
        r, c = raw[m], m
        for x in members[m]:
            if not m & larger[x]:
                d = m ^ (1 << x)
                if value[d] > r:
                    r, c = value[d], best[d]
        value[m], best[m] = r, c
        assert c & m == c and raw[c] == r
    return raw, value, best


def envelope():
    # Retention probabilities at u, t and a+t are 1/3, 2/3 and 7/9. At a use 1/3.
    low, high, more = sums(1, 2), sums(2, 1), sums(7, 2)
    raw, R, K = optimum(low, high)
    _, S, _ = optimum(low, more)  # S includes a common factor of 3**5
    c = Counter()
    for H in A[1:]:
        if R[H] > raw[H]:
            c["strict optimizations"] += 1
        assert S[H] <= sum(2 ** (5 - size(x)) * R[force(H, x)] for x in members[H])
        c["exposures"] += 1
        for X in members[H]:
            Q = force(H, X)
            k = K[Q]
            assert R[Q] > 0
            c["sections"] += 1
            for Y in members[k]:
                assert R[force(Q, Y)] * 2 ** size(Y) >= R[Q]
                c["local"] += 1
            for v in bits(U):
                if 2 * R[force(Q, v)] < R[Q]:
                    assert not (k >> v) & 1
                    c["labels"] += 1
            # Allow all candidate sets up to s. This also tests any smaller subfamily.
            u = Q
            for s in range(1, 6):
                for Y in members[Q]:
                    if size(Y) == s and (u >> Y) & 1 and R[force(Q, Y)] * 2**s < R[Q]:
                        u &= ~(larger[Y] | (1 << Y))
                assert k & u == k and R[u] >= R[Q]
                c["inherited"] += 1
    star = sum(1 << x for x in legal(U, [1 | v for v in (2, 4, 8, 16)]))
    assert raw[star] < R[star] == Fraction(1, 2)
    print("five-point star", raw[star], R[star])
    print("envelope", sorted(c.items()))


def record_test():
    # Retentions 1/8 and 1/2. Multiplying every score by the same factor is safe here.
    low, high = sums(1, 7), sums(1, 1)
    _, v, best = optimum(low, high)
    toll = Counter()
    for H in antichains(U):
        h = sum(1 << x for x in legal(U, H))
        k = max(map(size, H), default=0)
        if k < 2:
            continue
        for s in range((k + 1) // 2, k):
            seen = {}
            for X in members[h]:
                Q = force(h, X)
                tails = {e & ~X for e in H}
                minimal = [
                    f for f in tails if not any(a != f and a & f == a for a in tails)
                ]
                for F in minimal:
                    P = [B for B in subsets(F) if 4 ** size(B) * v[force(Q, B)] >= v[Q]]
                    if any(size(B) <= s and B not in P for B in subsets(F)):
                        toll["early"] += 1
                        continue
                    L = max(map(size, P))
                    assert s <= L < size(F)
                    for B in P:
                        if size(B) != L:
                            continue
                        Y, T = X | B, F ^ B
                        R = force(h, Y)
                        assert size(T) <= k - s
                        for w in bits(T):
                            assert 4 * v[force(R, w)] < v[R]
                            assert not (best[R] >> w) & 1
                            if (R >> w) & 1:
                                toll["legal labels"] += 1
                        chosen = min(e for e in H if e & (Y | T) == e)
                        assert (F & chosen) == F and Y & ~F == X
                        assert seen.setdefault((Y, T, F), (X, F)) == (X, F)
                        toll["records"] += 1
                        if size(T) > 1:
                            toll["multiple labels"] += 1
    print("score decoder", sorted(toll.items()))


if __name__ == "__main__":
    envelope()
    record_test()
    queries.codes()
    queries.routes()
