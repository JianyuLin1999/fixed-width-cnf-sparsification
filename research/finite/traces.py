"""Exhaustive price and pivotal checks for the two trace conditions."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

from restriction import integral, tests


def clutters(pool, selected=()):
    yield selected
    for i, e in enumerate(pool):
        # A proper superset of e has a larger binary representation.
        rest = tuple(u for u in pool[i + 1 :] if e & u != e)
        yield from clutters(rest, selected + (e,))


def layers(h, c):
    return Counter((u.bit_count() for u in {e & c for e in h} if u))


def audit(n):
    universe = range(1 << n)
    q = Q(1, 8)
    tau = integral((q,) * n)
    cases = legal = switches = improved = laminar = branched = 0
    for h in clutters(tuple(universe[1:])):
        cases += 1
        price = tau(h)
        restrictions = {u for e in h for u in tests(e)}
        sizes = {c: layers(h, c) for c in restrictions}
        d = max([1] + [(m[2] - 1) // c.bit_count() + 1 for c, m in sizes.items()])
        for c, m in sizes.items():
            assert all(count <= c.bit_count() * (24 * d) ** (j - 1) for j, count in m.items())
        incomparable = [
            (a, b)
            for e in h
            for a, b in combinations({e & u for u in h if (e & u).bit_count() >= 2}, 2)
            if a & b not in (a, b)
        ]
        nested_or_disjoint = not any(a & b for a, b in incomparable)
        if nested_or_disjoint:
            laminar += 1
            branched += bool(incomparable)
            for c, m in sizes.items():
                assert all(j * count <= c.bit_count() for j, count in m.items())

        @lru_cache(None)
        def fee(f):
            return tau(tuple(e for e in h if f & e == f))

        # Odds 2 give configuration weights 2^|X| before normalization.
        # Work with the exact star minimum on the legal side, then enumerate
        # all deletions from each illegal configuration independently.
        left = right = 0
        fair = 0
        for x in universe:
            present = [e for e in h if x & e == e]
            if not present:
                fair += 1
                diff = {e & ~x for e in h}
                small = [u for u in diff if not any(v != u and v & u == v for v in diff)]
                weight = sum(fee(f) for f in small)
                raw = sum(q ** f.bit_count() for f in small)
                assert price <= weight <= raw
                improved += weight < raw
                legal += 1
                switches += len(small)
                left += (1 << x.bit_count()) * weight
            else:
                core = x
                for e in present:
                    core &= e
                traces = {e & core for e in h}
                for f in tests(core):
                    upper = sum(q ** t.bit_count() for t in traces if f & t == f)
                    assert fee(f) <= upper
                    right += (1 << (x.bit_count() - f.bit_count())) * fee(f)
        assert left == right
        # At p=1/2=4q this sufficient rational bound implies Z <= exp(-tau).
        if nested_or_disjoint:
            assert Q(fair, 1 << n) <= 1 - price
    assert cases == 7580 and improved and branched
    print("Antichains on five points, excluding the empty edge", cases)
    print("Laminar families, including the empty family", laminar)
    print("Laminar families with disjoint incomparable traces of size at least two", branched)
    print("Legal configurations and minimal differences", legal, switches)
    print("Strict savings from star prices", improved)


def full_kernel(n, m):
    root = (1 << n) - 1
    h = (root,) + tuple(
        f | (1 << (n + (f.bit_count() - 1) * m + i))
        for f in tests(root)
        if f != root
        for i in range(m)
    )
    assert len(set(h)) == len(h)
    assert all(e & f not in (e, f) for e, f in combinations(h, 2))
    q = Q(1, m)
    w = Q(2, 3)
    tau = integral((q,) * (n + (n - 1) * m))
    value = 0
    for f in tests(root):
        price = tau(tuple(e for e in h if e & f == f))
        assert price == q ** f.bit_count()
        value += w ** (1 - f.bit_count()) * price
    assert value == w * ((1 + q / w) ** n - 1)
    assert value >= n * q * (1 + ((n - 1) // 2) * q / w)
    print("Exact kernel for n, m, q, odds and kernel", n, m, q, w, value)


if __name__ == "__main__":
    audit(5)
    full_kernel(3, 4)
    full_kernel(5, 2)
