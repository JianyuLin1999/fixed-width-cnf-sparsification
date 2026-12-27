"""Exhaustive checks of graph optima, omission frequencies and mixed test costs.

A mask records the vertices at which *no* singleton test is bought.
For weights a[v]/d, vertex masses are in units of 1/d and all test
prices are in units of 1/d**2. A forced vertex is a singleton edge.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def subsets(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def tables(a, pairs):
    """Vertex mass and the cost of all internal edges for each mask."""
    nbr = [0] * len(a)
    for u, v in pairs:
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u
    mass, edges = [0], [0]
    for v, w in enumerate(a):
        # Add v to each earlier mask, counting each new edge once.
        edges += [cost + w * mass[nbr[v] & mask] for mask, cost in enumerate(edges)]
        mass += [value + w for value in mass]
    return nbr, mass, edges


def prices(d, mass, edges):
    return [d * (mass[-1] - value) + cost for value, cost in zip(mass, edges)]


def cut_gap(a, d, nbr, mass, freq, size, live, cut):
    """Left minus right of cut_balance, multiplied by size * d**2."""
    gap = 0
    for v, w in enumerate(a):
        if not (live >> v & 1):
            continue
        degree = mass[nbr[v] & cut]
        if cut >> v & 1:
            gap += w * (size - 2 * freq[v]) * (2*d - degree)
        else:
            gap -= 2 * w * freq[v] * min(d, degree)
    return gap


def keep_gap(a, d, nbr, mass, edges, freq, size, live, cut):
    """Gap for the first averaged inequality of F3, scaled by size * d**2."""
    gap = size * (d * mass[cut] - edges[cut])
    for v, w in enumerate(a):
        if live >> v & 1:
            cost = d if cut >> v & 1 else min(d, mass[nbr[v] & cut])
            gap -= w * freq[v] * cost
    return gap


def cross_gap(a, d, nbr, mass, edges, mask, live, cut):
    """Single-label cross_bill gap in test prices, before doubling."""
    covered = cut & ~mask
    exterior = (mask & live) & ~cut
    boundary = sum(w * min(d, mass[nbr[v] & cut]) for v, w in enumerate(a)
                   if exterior >> v & 1)
    return d * (mass[covered] - mass[cut & mask]) - edges[covered] - boundary


def check_families(a, d, nbr, mass, edges, price, pure, counts, optimal=True):
    """Check all nonempty subfamilies and all subsets of their varying vertices."""
    for k in range(1, len(pure) + 1):
        for family in combinations(pure, k):
            used = live = 0
            for mask in family:
                used |= mask
                live |= mask ^ family[0]
            # The core of the covers consists of vertices absent from every mask.
            remaining = price - d * (mass[-1] - mass[used])
            assert k <= 2 ** (remaining // (d*d))
            counts["families"] += 1
            freq = [sum(mask >> v & 1 for mask in family) for v in range(len(a))]
            low = all(mass[nbr[v] & live] <= 2*d for v in range(len(a)) if live >> v & 1)
            counts["low"] += low and k > 1
            # The residual problem is on the varying vertices alone.
            alpha = mass[live & family[0]]
            assert all(mass[live & mask] == alpha for mask in family)
            exact = max(d * (mass[s] - alpha) - edges[s] for s in subsets(live))
            best = 0
            for cut in subsets(live):
                best = max(best, keep_gap(a, d, nbr, mass, edges, freq, k, live, cut))
                gap = cut_gap(a, d, nbr, mass, freq, k, live, cut)
                assert gap <= 0, (a, d, nbr, family, cut, gap)
                singles = [cross_gap(a, d, nbr, mass, edges, s, live, cut) for s in family]
                assert gap == 2 * sum(singles)
                if optimal:
                    assert max(singles) <= 0
                counts["cuts"] += 1
                counts["strict"] += gap < 0
            assert best == k * exact
            if optimal:
                assert best == 0


def four_vertices(values, d):
    pairs = list(combinations(range(4), 2))
    counts = Counter()
    sizes = Counter()
    for flags in product((0, 1), repeat=len(pairs)):
        graph = [edge for edge, flag in zip(pairs, flags) if flag]
        for a in product(values, repeat=4):
            nbr, mass, edges = tables(a, graph)
            cost = prices(d, mass, edges)
            for forced in range(16):
                available = list(subsets(15 ^ forced))
                price = min(cost[mask] for mask in available)
                pure = [mask for mask in available if not edges[mask] and cost[mask] == price]
                sizes[len(pure)] += 1
                assert len(pure) <= 2 ** (price // (d*d))
                check_families(a, d, nbr, mass, edges, price, pure, counts)
    assert sum(sizes.values()) == 1024 * len(values)**4
    print("Four vertices, weights", ", ".join(str(Fraction(w, d)) for w in values))
    print("Systems", sum(sizes.values()), "pure optima histogram", sorted(sizes.items()))
    print("Families", counts["families"],
          "of size > 1 with varying weighted degrees <= 2", counts["low"])
    print("Cuts", counts["cuts"], "strict", counts["strict"])


def star_exchange(stars, mass, edges, d):
    """Check all cuts for the capacitated exchange of each pair of stars."""
    checks = 0
    for first, second in combinations(stars, 2):
        left, right = first & ~second, second & ~first
        assert mass[left] == mass[right]
        for x, y in product(subsets(left), subsets(right)):
            # x and y each lie in an independent set, so all edges are cross edges.
            assert edges[x | y] >= d * (mass[x] + mass[y] - mass[left])
            checks += 1
    assert checks == len(stars) * (len(stars) - 1) // 2 * 8 * 8
    return checks


def star_system(m, vertices, a, d):
    """Join disjoint subsets. Check the vertex minima and all exchanges."""
    indices = range(len(vertices))
    graph = [(i, j) for i, j in combinations(indices, 2)
             if set(vertices[i]).isdisjoint(vertices[j])]
    stars = [sum(1 << v for v, pair in enumerate(vertices) if i in pair) for i in range(m)]
    nbr, mass, edges = tables(a, graph)
    cost = prices(d, mass, edges)
    vertex_price = min(value for s, value in enumerate(cost) if not edges[s])
    ordinary = {s for s, value in enumerate(cost) if not edges[s] and value == vertex_price}
    assert ordinary == set(stars)
    full = len(mass) - 1
    price = min(cost)
    for star in stars:
        # Once the unbought vertices of the cover are fixed, those of its
        # independent complement can be optimized one at a time.
        gain = max(cross_gap(a, d, nbr, mass, edges, star, full, cut)
                   for cut in subsets(full ^ star))
        assert gain == vertex_price - price
        for v in indices:
            if not (star >> v & 1):
                assert mass[star & nbr[v]] >= d
    exchanges = star_exchange(stars, mass, edges, d)
    return stars, nbr, mass, edges, cost, vertex_price, exchanges


def tie_mask(four):
    """Vertices on which four distinct stars split 2:2."""
    return sum(1 << v for v in range(10) if sum(s >> v & 1 for s in four) == 2)


def kneser(c):
    """KG(5,2) has the ten pairs on five symbols as vertices."""
    vertices = list(combinations(range(5), 2))
    a, d = (c.numerator,) * 10, c.denominator
    stars, nbr, mass, edges, cost, vertex_price, exchanges = star_system(5, vertices, a, d)
    unit = d*d
    price = min(cost)
    best = {s for s, value in enumerate(cost) if value == price}
    assert vertex_price == 6*c*unit
    ties = set()
    for four in combinations(stars, 4):
        tie = tie_mask(four)
        assert mass[tie] == 6*c*d and edges[tie] == 3*c*c*unit
        assert (cost[tie] >= vertex_price) == (c >= Fraction(2, 3))
        ties.add(tie)
    assert len(ties) == 5
    expected = set()
    if c <= Fraction(2, 3):
        expected.update(ties)
    if c >= Fraction(2, 3):
        expected.update(stars)
    assert best == expected
    assert Fraction(price, unit) == min(6*c, 4*c + 3*c*c)

    # This cut can detect that the five vertex minima fail to be test optima.
    all_vertices = (1 << 10) - 1
    freq = [sum(s >> v & 1 for s in stars) for v in range(10)]
    gap = Fraction(cut_gap(a, d, nbr, mass, freq, 5, all_vertices, all_vertices), 5*unit)
    assert gap == 2*c*(2 - 3*c)
    pure = best.intersection(stars)
    counts = Counter()
    check_families(a, d, nbr, mass, edges, price, pure, counts)
    print("KG(5,2) weight", c, "vertex price", 6*c, "test price", Fraction(price, unit),
          "pure", len(pure), "mixed", len(best - pure))
    print("Exchange cuts", exchanges, "four-star tests", len(ties),
          "five-star full cut gap", gap, "pure family cuts", counts["cuts"])


def four_symbols():
    """A four-star tie beats the vertex minimum despite all averaged cuts."""
    vertices = list(combinations(range(4), 2)) + [(i,) for i in range(4)]
    a, d = (5,) * 6 + (6,) * 4, 10
    stars, nbr, mass, edges, cost, vertex_price, exchanges = star_system(4, vertices, a, d)
    counts = Counter()
    check_families(a, d, nbr, mass, edges, vertex_price, stars, counts, optimal=False)
    assert counts["families"] == 15 and counts["cuts"] == 3460
    # Check the single-cover tests on every subset of its six covered vertices.
    for star in stars:
        assert min(cost[s] for s in subsets(1023 ^ star)) >= vertex_price
    tie = tie_mask(stars)
    assert tie == 63 and mass[tie] == 30 and edges[tie] == 75
    # Averaging loses information. The two single-label violations per star
    # use the covered pairs, with or without the star's singleton vertex.
    for star in stars:
        gaps = [cross_gap(a, d, nbr, mass, edges, star, 1023, cut) for cut in range(1024)]
        outside = tie & ~star
        assert {cut: gap for cut, gap in enumerate(gaps) if gap > 0} == {
            outside: 15, outside | (star & ~tie): 15}
    freq = [sum(mask >> v & 1 for mask in stars) for v in range(10)]
    assert keep_gap(a, d, nbr, mass, edges, freq, 4, 1023, tie) == 4 * 15
    price = min(cost)
    assert [s for s, value in enumerate(cost) if value == price] == [tie]
    assert cost[tie] == 315 < vertex_price == 330
    print("Four symbols, pair weight 1/2, singleton weight 3/5")
    print("Exchange cuts", exchanges, "single-cover tests", 4*64,
          "family cuts", counts["cuts"], "strict", counts["strict"])
    print("Single-label violations on the full four-star family", 2*len(stars), "of", 4*1024)
    print("First averaged inequality gap at the six pairs", Fraction(15, d*d))
    print("Vertex price", Fraction(vertex_price, d*d),
          "unique optimal tie test", Fraction(cost[tie], d*d))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    four_vertices((1, 2, 3), 2)
    four_vertices((3, 4, 7, 8), 7)
    for weight in (Fraction(1, 2), Fraction(2, 3), Fraction(5, 7)):
        kneser(weight)
    four_symbols()
    print("PASS")
