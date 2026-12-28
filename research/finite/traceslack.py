"""Exact tests of trace budgets and the neighborhood of an exchange.

A label is an independent omission mask. Each choice of singletons
leaves the internal edges of the omission mask to be bought. For integer
weights scaled by d, the resulting mixed costs are scaled by d squared.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from operator import or_

from jointrace import graphs, varying
from omit import prices, tables


def capacities(labels, mass, d):
    """Check all qualifying restrictions and anchors. Mass is in units of 1/d."""
    counts = Counter()
    for n in range(2, len(labels) + 1):
        for family in combinations(labels, n):
            live = varying(family)
            r = max(sum(bool(x & bit) for x in family) for bit in bits(live))
            # The best admissible q tests existence of any such pair (r, q).
            q = n // r
            if r > 2 and not (q >= 3 and n <= 2**q + 3):
                continue
            price = mass(live & ~family[0])
            if r <= 2:
                assert d * n <= 2 * price
            else:
                assert price >= (q + 1) * d
            for anchor in family:
                parts = defaultdict(list)
                for x in family:
                    parts[x & anchor & live].append(x)
                total = 0
                for trace, part in parts.items():
                    residual = mass(varying(part) & ~part[0])
                    if trace and len(part) > 1:
                        assert r > 2 and price - residual >= q * d
                        counts["collisions"] += 1
                    if r > 2 and len(part) > 1:
                        assert price - residual >= (2 if len(part) == 2 else 1) * d
                    total += 2 ** (residual // d)
                assert n <= total <= 2 ** (price // d)
                counts["rare" if r <= 2 else "general"] += 1
                counts["excess"] += total > n
                counts["endpoint"] += r > 2 and n == 2**q + 3
    return counts


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def small_examples():
    edges = [(x, y) for x, y in combinations(range(9), 2)
             if x // 3 != y // 3 and x % 3 != y % 3]
    lines = {sum(1 << i for i in range(9) if coord(i) == k)
             for coord in (lambda i: i // 3, lambda i: i % 3) for k in range(3)}
    for a in ([18 if i % 4 == 0 else 21 for i in range(9)], [20] * 9):
        _, mass, cost = tables(a, edges)
        test = prices(21, mass, cost)
        price = min(test)
        assert price == 21**2 * Fraction(40, 7)
        assert {i for i, x in enumerate(test) if x == price and not cost[i]} == lines
        counts = capacities(sorted(lines), mass.__getitem__, 21)
        assert counts["rare"] == 186
        print("Grid, diagonal/off-diagonal", Fraction(a[0], 21), Fraction(a[1], 21),
              "price", Fraction(price, 21**2), "rare anchors", counts["rare"],
              "trace sum above family size", counts["excess"])

    # Two disjoint 4-cliques give sixteen labels and multiplicities up to four.
    edges = [(x, y) for x, y in combinations(range(8), 2) if x // 4 == y // 4]
    _, mass, cost = tables([1] * 8, edges)
    test = prices(1, mass, cost)
    price = min(test)
    pure = [i for i, x in enumerate(test) if x == price and not cost[i]]
    assert len(pure) == 16 and price == 6
    counts = capacities(pure, mass.__getitem__, 1)
    print("Two cliques, rare anchors", counts["rare"], "higher multiplicity", counts["general"],
          "at n = 2^q + 3", counts["endpoint"], "repeated nonempty traces", counts["collisions"])


def overlap_example():
    """All subfamilies of a unit K4 plus a disjoint unit edge, using omission masks."""
    _, mass, cost = tables([1] * 6, [*combinations(range(4), 2), (4, 5)])
    test = prices(1, mass, cost)
    price = min(test)
    labels = [i for i, x in enumerate(test) if x == price and not cost[i]]
    assert price == 4 and len(labels) == 8

    def residual(family):
        return mass[varying(family) & ~family[0]]

    counts = Counter()
    for n in range(2, len(labels) + 1):
        for family in combinations(labels, n):
            m = residual(family)
            for anchor in family:
                parts = defaultdict(list)
                for x in family:
                    parts[anchor & ~x].append(x)
                cap = {a: 2 ** residual(p) for a, p in parts.items()}
                assert n <= sum(cap.values()) <= 2**m
                for a, p in parts.items():
                    if len(p) < 2:
                        continue
                    low = [b for b in parts if b and mass[a & b] < 1]
                    group = [anchor] + [x for b in low for x in parts[b]]
                    assert not any(varying(p) & x for x in group)
                    assert residual(group) + residual(p) + 1 <= m
                    assert 2 * cap[a] * len(group) <= 2**m
                    assert all(residual(p) + residual(parts[b]) + 2 <= m for b in low)
                    counts["pairs"] += 1
                    if cap[a] > len(p):
                        assert all(cap[b] == len(parts[b]) for b in low)
                        total = 2 * cap[a] * (1 + sum(cap[b] for b in low))
                        assert total <= 2**m
                        counts["tight"] += bool(low) and total == 2**m
                        if n == 8 and low:
                            assert (len(p), cap[a], len(group), total) == (3, 4, 2, 16)
                            assert sum(cap.values()) == 10
                            counts["full family"] += 1
    assert counts["full family"] == 8
    print("Unit K4 plus edge, anchored nonsingleton classes", counts["pairs"],
          "tight products with slack and a partner", counts["tight"],
          "of which full family", counts["full family"])


def check_claws():
    """Classify light claws before testing the integer bound on six vertices."""
    counts = Counter()
    for edges in graphs(6):
        nbr, _, cost = tables([1] * 6, edges)
        claws = [(v, s) for v, neighbors in enumerate(nbr) for s in range(64)
                 if s.bit_count() == 3 and not (s & ~neighbors) and not cost[s]]
        for weights in product((1, 2, 3), repeat=6):
            _, mass, cost = tables(weights, edges)
            arms = [0] * 6
            for v, leaves in claws:
                if mass[leaves] < 6:
                    arms[v] |= leaves
            facing = any((arms[u] >> v) & (arms[v] >> u) & 1 for u, v in edges)
            adjacent = any(arms[u] and arms[v] for u, v in edges)
            assert not facing or adjacent
            test = prices(3, mass, cost)
            price = min(test)
            pure = sum(x == price and not cost[i] for i, x in enumerate(test))
            assert pure <= 2 ** (price // 9)
            counts["all"] += 1
            counts["facing"] += facing
            counts["adjacent only"] += adjacent and not facing
            counts["ties"] += not facing and pure >= 2
    print("Six vertices, weighted cases", counts["all"], "facing claws", counts["facing"],
          "adjacent centers without facing", counts["adjacent only"],
          "pure ties without facing", counts["ties"])


def boundary(nbr, labels, independent, p, d):
    """All disjoint independent shore pairs with a unit across at each point."""
    def mass(s):
        return p * s.bit_count()

    assert all(mass(nbr[v] & x) >= d for v in nbr for x in labels if not v & x)
    shores = [s for s in independent if mass(s) >= d]
    counts = Counter()
    for a, b in product(shores, repeat=2):
        if a & b or any(mass(nbr[v] & b) < d for v in bits(a)) or any(
                mass(nbr[v] & a) < d for v in bits(b)):
            continue
        meet = [x for x in labels if x & a and x & b]
        front = reduce(or_, (nbr[v] for v in bits(a)))
        triples = 0
        for triple in combinations(meet, 3):
            if all(x & ~y & a for x in triple for y in triple if x != y):
                triples += 1
                for x, y in product(triple, repeat=2):
                    if x != y:
                        assert mass(front & x & ~y) >= d
                        assert mass(front & x & ~y & ~b) >= 2 * d - mass(b)
        assert triples
        assert all(mass(nbr[v] & ~b) >= 2 * d - mass(b) for v in bits(a))
        assert mass(front) >= max(3 * d, 6 * d - 2 * mass(b))
        assert mass(front & ~b) >= 3 * (2 * d - mass(b))
        counts["shores"] += 1
        counts["triples"] += triples
        counts["tight"] += mass(front) == max(3 * d, 6 * d - 2 * mass(b))
        counts["strong"] += 2 * mass(b) < 3 * d
    assert counts["shores"] > 0
    # Complements of independent sets give every projection onto a vertex cover.
    full = sum(nbr)
    for omit in independent:
        s = full ^ omit
        centers = [x & s for x in labels]
        assert all((x ^ y).bit_count() >= 3 for x, y in combinations(centers, 2))
        ball = {x ^ bit for x in centers for bit in [0, *bits(s)]}
        assert len(ball) == len(labels) * (1 + s.bit_count()) <= 2**s.bit_count()
    print("Oriented shores", counts["shores"], "incomparable triples", counts["triples"],
          "tight", counts["tight"], "strong branch", counts["strong"],
          "Hamming packings", len(independent))


def kneser(n, weights):
    """Two unit sets share an omitting star iff their symbol supports overlap."""
    pairs = [2**i + 2**j for i, j in combinations(range(n), 2)]
    labels = [sum(1 << i for i, pair in enumerate(pairs) if pair >> j & 1) for j in range(n)]
    nbr = {1 << i: sum(1 << j for j, b in enumerate(pairs) if not a & b)
           for i, a in enumerate(pairs)}
    edges = [0]
    for neighbors in nbr.values():
        edges += [e + (s & neighbors).bit_count() for s, e in enumerate(edges)]
    independent = [s for s, e in enumerate(edges) if not e]
    assert {s for s in independent if s.bit_count() >= n - 1} == set(labels)
    # At each cardinality retain the fewest induced edges.
    cheapest = [len(edges)] * (len(pairs) + 1)
    for mask, e in enumerate(edges):
        k = mask.bit_count()
        if e < cheapest[k]:
            cheapest[k] = e
    # The star price is optimal iff c*e >= k-(n-1) for every k-set with e edges.
    threshold = max(Fraction(k - n + 1, e) for k, e in enumerate(cheapest) if e)
    print(f"KG({n},2) star threshold", threshold)
    for p, d, expected, double in weights:
        k = (d + p - 1) // p
        # Minimal unit sets have k vertices. Disjoint symbol supports are
        # equivalent here to a complete bipartite graph across the sets.
        supports = {reduce(or_, group) for group in combinations(pairs, k)}
        shared = all(x & y for x, y in combinations(supports, 2))
        assert shared == double
        gain = max(k * d - p * e for k, e in enumerate(cheapest))
        price = Fraction(p * (d * len(pairs) - gain), d * d)
        assert price == expected
        pure = gain == d * (n - 1)
        assert pure == (Fraction(p, d) >= threshold)
        print("Weight", Fraction(p, d), "price", price, "pure optima", n if pure else 0,
              "double meeting", shared)
        if pure:
            counts = capacities(labels, lambda s: p * s.bit_count(), d)
            assert counts["rare"] == n * (2**(n - 1) - 1)
        if shared:
            boundary(nbr, labels, independent, p, d)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    small_examples()
    overlap_example()
    check_claws()
    kneser(5, [(1, 2, Fraction(11, 4), True), (2, 3, 4, True)])
    kneser(6, [(1, 3, Fraction(10, 3), False)])
    kneser(7, [(1, 4, Fraction(59, 16), True), (4, 15, 4, True)])
    print("PASS")
