"""Exact checks for the two-exposure switch and weighted fingerprints.

Vertices are bits. The queries on sets of at most four vertices use integer
odds 2**k-1 and beta in eighths. Comparisons of log masses are comparisons of
eighth powers of rationals. No entropy optimization or Lean code is called.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from queries import antichains
from restriction import bits, integral


def subsets(a):
    b = a
    while b:
        yield b
        b = (b - 1) & a
    yield 0


def below(a, b):
    return not (a & ~b)


def legal(edges, x):
    return all(not below(e, x) for e in edges)


def minimal(edges):
    return {f for f in edges if not any(g != f and below(g, f) for g in edges)}


def records(edges, ground, rank, count):
    """Independently reconstruct every input and output fiber in (24)-(25)."""
    active = [x for x in subsets(ground) if legal(edges, x)]
    inputs = {x: set() for x in active}
    outputs = {x: [] for x in active}
    for e in edges:
        for f in subsets(e):
            if 2 * f.bit_count() <= rank:
                continue
            r = e ^ f
            # The test ignores e. Check this on all inputs, including illegal ones.
            def test(z):
                u = r | (z & ~f)
                if any(below(d, u | f) and not below(f, d) for d in edges):
                    return False
                return next(d for d in edges if below(f, d) and below(d, u | f)) == e

            accept = {z for z in subsets(ground) if test(z)}
            for z in subsets(ground):
                assert (z in accept) == ((z & ~e) in accept)
                if z in accept:
                    assert all(y in accept for y in subsets(z))
            count["tests"] += 1
            for z in active:
                if z not in accept:
                    continue
                if below(r, z):
                    inputs[z].add((f, e))
                for i in bits(f):
                    v = 1 << i
                    if below(e ^ v, z):
                        outputs[z].append((v, f, e))
    for x in active:
        live = minimal({e & ~x for e in edges})
        for f in live:
            if 2 * f.bit_count() > rank:
                e = next(e for e in edges if e & ~x == f)
                assert (f, e) in inputs[x]
                count["long"] += 1
        blocked = {1 << i for i in bits(ground) if not legal(edges, x | (1 << i))}
        seen = set()
        for v, f, e in outputs[x]:
            assert v in blocked and below(e, x | v)
            assert all(below(f, d) for d in edges if below(d, x | v))
            assert (v, f) not in seen
            seen.add((v, f))
            count["outputs"] += 1
        assert len(seen) <= (1 << rank) * len(blocked)
        count["exposures"] += 1


def switch():
    count = Counter()
    for edges in antichains(15):
        for rank in (2, 4):
            if any(e.bit_count() > rank for e in edges):
                continue
            for order in (edges, edges[::-1]):
                records(order, 15, rank, count)
                count["orders"] += 1
    print("switch:", count["orders"], "ordered instances,", count["tests"], "decreasing tests")
    print("records:", count["exposures"], "exposures,", count["long"], "long residuals,",
          count["outputs"], "output records")


def family(edges, k, eighths, denominator):
    """One system. Return the selection rule and the exact charges for each set."""
    n = len(k)
    ground = (1 << n) - 1
    beta = [Q(x, 8) for x in eighths]
    odds = [(1 << x) - 1 for x in k]
    w = [Q(x, denominator) for x in k]
    cost = integral(w)
    sets = list(subsets(ground))
    base = {a: 1 << sum((8 - eighths[i]) * k[i] for i in bits(a)) for a in sets}
    # base[a] = exp(8 B(a)) and pay[a] = exp(8 Y(a)).
    pay = {a: prod((Q(1 << k[i], 1 - beta[i]) ** 8 for i in bits(a)), start=Q(1))
           for a in sets}
    activity = {a: prod(odds[i] for i in bits(a)) for a in sets}

    @lru_cache(None)
    def mass(s, a):
        return sum(activity[x] for x in subsets(a) if legal(edges, s | x))

    def ratio(s, a):
        return Q(mass(s, a) ** 8, base[a])

    def entropy():
        # (34) in base two. Both sides are compared as integers, even at zero weights.
        for s in sets:
            if legal(edges, s):
                for a in subsets(ground ^ s):
                    incident = sum(k[i] * (1 << k[i]) * mass(s | (1 << i), a ^ (1 << i))
                                   for i in bits(a))
                    value = mass(s, a)
                    assert 1 << incident <= value**value
                    yield 1

    @lru_cache(None)
    def worst(s, u):
        return min((ratio(s, a), a) for a in subsets(u))

    def walk(x, s, c):
        """Run the questions in [s,c] and check both branches at each pivot."""
        assert legal(edges, x) and below(s, x) and below(x, c)
        u = c ^ s
        before = pay[s] * base[u]
        start, _ = worst(s, u)
        while True:
            gap, a = worst(s, u)
            potential = pay[s] * base[u] * gap
            if gap == 1:
                break
            assert gap < 1 and a
            i = next(i for i in bits(a)
                     if (1 << k[i]) * mass(s | (1 << i), a ^ (1 << i))
                     <= (1 - beta[i]) * mass(s, a))
            v = 1 << i
            u ^= v
            for t in (s, s | v):
                if legal(edges, t):
                    assert pay[t] * base[u] * worst(t, u)[0] <= potential
            if x & v:
                s |= v
        assert pay[s] * base[u] <= before * start
        if start < 1:
            assert s | u != c
        return s, s | u

    def verify(s, c):
        # A test in a restriction must avoid every fingerprint vertex.
        for a in subsets(c):
            outside = a & ~s
            residual = tuple(e & outside for e in edges if below(e, a))
            assert 0 not in residual
            assert cost(residual) <= 3 * sum(beta[i] * w[i] for i in bits(outside))
        return 1 << c.bit_count()

    return worst, walk, verify, sum(entropy())


def cells(systems, denominator, count):
    n = len(systems[0][1])
    ground = (1 << n) - 1
    trees = [family(*data, denominator) for data in systems]
    inputs = [x for x in subsets(ground) if all(legal(e, x) for e, _, _ in systems)]
    count["entropy"] += sum(tree[3] for tree in trees)
    pairs = {}
    for x in inputs:
        s, c = 0, ground
        while True:
            tree = next((tree for tree in trees if tree[0](s, c ^ s)[0] < 1), None)
            if tree is None:
                break
            t, d = tree[1](x, s, c)
            assert below(s, t) and below(d, c) and d != c
            s, c = t, d
        assert below(s, x) and below(x, c)
        pairs[x] = (s, c)
    for s, c in set(pairs.values()):
        assert pairs[s] == (s, c)
        for x in inputs:
            assert (pairs[x] == (s, c)) == (below(s, x) and below(x, c))
        if all(min(b) >= 1 for _, _, b in systems):
            # (40) with multiplier 8, charging 1 per selected vertex.
            # log(2) < 7/10, so this is a rational relaxation of (41).
            bound = sum(max((8 - b[i]) * k[i] for _, k, b in systems)
                        for i in bits(ground ^ c))
            assert 10 * s.bit_count() <= 7 * bound
            count["charges"] += 1
        for _, _, verify, _ in trees:
            count["restrictions"] += verify(s, c)
        count["cells"] += 1
    count["inputs"] += len(inputs)
    count["systems"] += 1


def profiles():
    patterns = (
        ((1, 2, 3, 4), (1, 2, 1, 2)),
        ((4, 2, 1, 0), (2, 1, 2, 1)),
        ((2, 1, 0, 2), (1, 1, 2, 1)),
        ((1, 1, 1, 1), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (1, 2, 1, 2)),
    )
    for denominator in (2**61, 16):
        # t = denominator * log 2. The second time is a finite stress test
        # below the general sufficient threshold for these ranks.
        count = Counter()
        for e in antichains(15):
            for p in patterns:
                cells([(e, *p)], denominator, count)
            # Different antichains and weights on the same vertices.
            rotated = tuple((x >> 1) | ((x & 1) << 3) for x in e)
            cells([(e, *patterns[0]), (rotated, *patterns[1]), (e, *patterns[2])],
                  denominator, count)
        print("weights 1/%d:" % denominator, count["systems"], "systems,", count["inputs"],
              "inputs,", count["cells"], "cells,", count["restrictions"], "local covers,",
              count["entropy"], "entropy inequalities,", count["charges"], "charges")


def constants():
    # (18), (26) and (30) use these integer comparisons.
    z = Q(7, 10)
    assert 1 + z + z**2 / 2 + z**3 / 6 > 2
    assert 8**5 * 50**12 <= 119**12
    assert 16**5 * 50**12 <= 159**12
    assert Q(119, 200) + Q(159, 400) < 1
    assert Q(11, 4)**2 <= 8
    assert Q(3, 8) - 2 * (Q(11, 16) + Q(4, 8)) == -2
    for k in range(1, 129):
        for j in range(k + 1, 2 * k + 1):
            for n in range(2 * k - j + 1):
                m = n + j - 1
                assert 23 * m + 10 * k <= 56 * (j - 1)
        assert 2 + 2 * k + k + 2 <= 10 * k
    # Conditioning on independence alone fails the insertion bound (13).
    center = Q(1, 2**9 + 1)
    assert center < Q(1, 2 * 256)
    print("constants: rank through 256, rational exponent and nine-leaf obstruction")


if __name__ == "__main__":
    switch()
    profiles()
    constants()
