"""Exact checks at retention rates 1/4 and 1/2. A second exposure has rate 1/3."""

from collections import Counter

from queries import antichains, boundary, codes, legal, routes, size, subsets


def test():
    U = 31
    c = Counter()
    low = {x: 3 ** (5 - size(x)) for x in subsets(U)}
    # Low measures have denominator 4**5. High measures have denominator 2**5.
    for H in antichains(U):
        L = legal(U, H)
        c["families"] += 1
        for x in L:
            y = [s for s in L if x & s == x]
            d1, d2 = sum(low[v] for v in y), len(y)
            t1 = sum(low[v] for v in subsets(U) if (x | v) in L)
            t2 = sum(1 for v in subsets(U) if (x | v) in L)
            assert d1 * 4 ** size(x) == t1 and d2 * 2 ** size(x) == t2
            b = size(boundary(U, L, x))
            # The extra independent exposure must miss all b blocked points.
            assert (t2 << 5) * 3**b <= t1 * 2**b
            assert (d2 << 5) * 3**b <= d1 * 2 ** (b + size(x))
            c["tests"] += 1
            c["strict"] += int((t2 << 5) * 3**b < t1 * 2**b)
        for num, den in ((7, 8), (3, 4), (1, 2), (1, 4)):
            A = L

            def score(S):
                return den * (len(S) << 5) - num * sum(low[v] for v in S)

            if score(A) <= 0:
                continue
            c["positive"] += 1
            while True:
                for x in sorted(A, reverse=True):
                    b = size(boundary(U, A, x))
                    if den * 2 ** (size(x) + b) < num * 3**b:
                        B = frozenset(y for y in A if y & x != x)
                        assert score(B) >= score(A) > 0 and 0 in B
                        A = B
                        c["steps"] += 1
                        break
                else:
                    break
    assert c["steps"] > 0
    print("two intensities", sorted(c.items()))


if __name__ == "__main__":
    test()
    codes()
    routes()
