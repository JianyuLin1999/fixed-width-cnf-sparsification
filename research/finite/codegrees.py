"""Rational checks for the pair bounds and the pointwise trace method."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

from restriction import bits, integral, tests


def mask(vertices):
    return sum(1 << v for v in vertices)


def assignments(h, x, samples):
    q = Q(1, 4096)
    assert 256 * q <= x**2 <= 1 and all(e.bit_count() >= 5 for e in h)
    links = Counter()
    for e in h:
        for p in combinations(bits(e), 2):
            links[p] += x ** (e.bit_count() - 1)
    assert max(links.values()) <= 1

    toll = {e: x ** (e.bit_count() - 1) / 2 ** e.bit_count() for e in h}
    counts = Counter()
    for sample in samples:
        counts["samples"] += 1
        missing = {e: e & ~sample for e in h}
        inc = Counter()
        for e, diff in missing.items():
            if diff.bit_count() == 1:
                inc[diff] += toll[e]
        # 1 < log 3 < 10/9 by the series for 2 atanh(1/2).
        assert all(d <= 1 or d >= Q(10, 9) for d in inc.values())
        hot = sum(v for v in inc if inc[v] > 1)
        counts["hot"] += hot.bit_count()
        bills = Counter()
        for e in h:
            if e & hot:
                continue
            if missing[e].bit_count() < 2:
                choices = [e]
            else:
                possible = [g for g, d in missing.items() if d.bit_count() >= 2 and d & e == d]
                shortest = min(g.bit_count() for g in possible)
                choices = [g for g in possible if g.bit_count() == shortest]
            # Count every tie against each possible witness.
            for g in choices:
                counts["assignments"] += 1
                counts["shorter"] += g.bit_count() < e.bit_count()
                assert not g & hot and missing[g] & e == missing[g]
                bills[g] += q ** e.bit_count()
        for g, bill in bills.items():
            size = g.bit_count()
            assert bill <= q * (q / x) ** (size - 1)
            delta = sum(toll[f] for f, d in missing.items() if d and d & g == d)
            easy = sum(inc[1 << v] for v in bits(g))
            assert easy <= size and 0 <= delta - easy <= 1
            assert 3 * 24**size * bill <= toll[g] * q / 4  # t = 1
    return counts


def penalty():
    # All configurations on seven points, many ties and nonminimal edges.
    h = tuple(e for e in range(128) if e.bit_count() >= 5)
    totals = assignments(h, Q(1, 2), range(128))
    # An antichain with a shorter witness that shares just two points.
    h = (mask(range(5)), mask((0, 1, 5, 6, 7, 8)))
    check = assignments(h, Q(1, 2), range(512))
    assert check["shorter"]
    totals.update(check)
    # A point with 36 disjoint petals can cross the singleton threshold.
    star = tuple(1 + (15 << (1 + 4 * i)) for i in range(36))
    h = star + (mask(range(145, 150)),)
    totals.update(assignments(h, Q(1), (0, (1 << 145) - 2, (1 << 150) - 1)))
    assert totals["hot"] == 1
    print("Witness checks", sorted(totals.items()))


def array():
    # Retain the used labels of the array and one extra center point.
    # Evaluate the neighbor bound on every subfamily of this small instance.
    l, b = 4, Q(4, 5)
    center = mask(range(9))
    h = [center]
    for i in range(l):
        for j in range(l):
            pos = 9 + 9 * (l * i + j)
            h.append(mask((i, l + j)) | mask(range(pos, pos + 9)))
    assert b * (1 + b) * center.bit_count() <= l**2  # q = n = 1
    assert max((e & f).bit_count() for e, f in combinations(h, 2)) == 2
    assert max(Counter(p for e in h for p in combinations(bits(e), 2)).values()) == 2
    neighbors = [
        mask(j for j, f in enumerate(h) if e != f and (e & f).bit_count() >= 2)
        for e in h
    ]
    caps = [int(b * e.bit_count()) for e in h]
    good, best = 0, Q(0)
    for a in range(1 << len(h)):
        if all((a & neighbors[i]).bit_count() <= caps[i] for i in bits(a)):
            good += 1
            mass = Q(a & 1, 2) + Q((a >> 1).bit_count(), 2 * l**2)
            best = max(best, mass)
    assert best == Q(23, 32) and 2 * best <= 1 + 1 / (1 + b)
    print("Reduced array, subfamilies, passing, largest mass", 1 << len(h), good, best)


def colors():
    # All labelled hypergraphs on four points, including containments.
    # h(4) = 2, s = 0, so only singletons are colored greedily.
    n = 4
    q = Q(1, 384)
    odds = Q(1, 2)  # intensity log(3/2) > 1/4 = 96q
    tau = integral((q,) * n)
    pairs = [mask(p) for p in combinations(range(n), 2)]

    @lru_cache(None)
    def kernel(part, s):
        return sum(
            odds ** (1 - p.bit_count()) * tau(tuple(e for e in part if p & e == p))
            for p in tests(s)
        )

    accepted = parts = used = 0
    for code in range(1 << ((1 << n) - 1)):
        h = tuple(i + 1 for i in bits(code))
        if any(sum(e & p == p for e in h) > 2 for p in pairs):
            continue
        accepted += 1
        for j in (0, 1):
            part = tuple(e for e in h if int(e.bit_count() > 2) == j)
            if not part:
                continue
            parts += 1
            rate = 1 / (1 + Q(32, (j + 1) * (j + 2)))
            for y in range(1 << n):
                present = [e for e in part if e & y == e]
                s = y if present else 0
                for e in present:
                    s &= e
                used += bool(s)
                assert rate * kernel(part, s) <= q * s.bit_count()
    print("Four points, families, admissible, nonempty parts, nonempty cores",
          1 << ((1 << n) - 1), accepted, parts, used)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    penalty()
    array()
    colors()
