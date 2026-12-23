"""Check interval decoding, the local excess and composition with integer arithmetic.

Here t is the odds and beta = 1/b. Raising the exponentials of the bounds
to the b-th power removes all roots, including at ties. A family is given
by its minimal forbidden sets and the complete list of legal subsets.
"""

from collections import Counter
from functools import lru_cache
from itertools import product

from queries import antichains, bits, legal, size, subsets


@lru_cache(None)
def price(edges):
    """Minimum integral price at q = 1/4, in units of 4^(-5)."""
    if not edges:
        return 0
    return min(
        4 ** (5 - size(f)) + price(tuple(e for e in edges if f & e != f))
        for f in subsets(edges[0])
        if f
    )


@lru_cache(None)
def query(L, t, b, S, C):
    # exp(b times the worst excess), attained at A
    num, den, A = 1, 1, 0
    for U in subsets(C ^ S):
        Z = sum(t ** size(x) for x in subsets(U) if x | S in L)
        m, n = (1 + t) ** ((b - 1) * size(U)), Z**b
        if m * den > n * num:
            num, den, A = m, n, U
    if not A:
        return num, den, 0, A
    for v in bits(A):
        Y = sum(t ** size(x) for x in subsets(A ^ v) if x | S | v in L)
        if (b * (1 + t) * Y) ** b <= (b - 1) ** b * den:
            return num, den, v, A
    raise AssertionError("positive excess without a query")


def encode(U, tests, I):
    S, C, path = 0, U, []
    while True:
        for j, (_, L, t, b) in enumerate(tests):
            num, den, v, A = query(L, t, b, S, C)
            if v:
                break
        else:
            return S, C, tuple(path)
        T, D = S, C
        while v:
            if v & I:
                S |= v
            else:
                C ^= v
            assert S & I == S and C & I == I
            v = query(L, t, b, S, C)[2]
        new, removed = size(S ^ T), size(D ^ C)
        assert removed > 0
        # fee * new + excess <= (1-beta) * log(1+t) * removed
        assert num * ((1 + t) * b**b) ** new <= (
            den * (b - 1) ** (b * new) * (1 + t) ** ((b - 1) * removed)
        )
        path.append((j, S, C, A))


@lru_cache(None)
def check_subsets(H, S, C):
    for B in subsets(C ^ S):
        edges = tuple(e & ~S for e in H if e & ~(B | S) == 0)
        assert 0 not in edges
        # tau_{1/4} at most (1/3)(1/4)|B| in these examples.
        assert 12 * price(edges) <= 4**5 * size(B)


def check(U, tests, count):
    count["instances"] += 1
    domain = set.intersection(*(set(test[1]) for test in tests))
    outputs = {I: encode(U, tests, I) for I in domain}
    for I, (S, C, path) in outputs.items():
        assert outputs[S] == (S, C, path)
        assert S & I == S and I & C == I
        count["inputs"] += 1
        if S != I:
            continue
        count["cells"] += 1
        if len(tests) > 1:
            count["multiple stages"] += len(path) > 1
            # The cumulative fingerprints are nested.
            count["two positive stages"] += len({p[1] for p in path} - {0}) >= 2
        for J in domain:
            assert (outputs[J][0] == S) == (J & S == S and J & C == J)
        for H, _, _, _ in tests:
            check_subsets(H, S, C)
            count["subset tests"] += 2 ** size(C ^ S)


def main():
    single = Counter()
    for H in antichains(31):
        L = legal(31, H)
        n, d, _, _ = query(L, 1, 4, 0, 31)
        # Compare the full support and the maximizer over all subsets.
        better = n > d and n * len(L) ** 4 > d * 2**15
        single["stronger correction"] += better
        if all(size(e) > 1 for e in H):
            single["stronger without singletons"] += better
        check(31, [(H, L, 1, 4)], single)
    pairs = Counter()
    families = [(H, legal(15, H)) for H in antichains(15)]
    for left, right in product(families, repeat=2):
        check(15, [(*left, 1, 6), (*right, 2, 10)], pairs)
    assert single["instances"] == 7580 and pairs["instances"] == 167**2
    assert single["stronger without singletons"] and pairs["two positive stages"]
    for title, counts in (("five points", single), ("ordered pairs on four points", pairs)):
        print(title)
        for key, value in sorted(counts.items()):
            print(f"  {key} = {value}")


if __name__ == "__main__":
    main()
