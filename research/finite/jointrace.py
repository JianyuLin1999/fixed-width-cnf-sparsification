"""Exact checks of trace partitions, joint counts and partial binary words.

Masks are sets of vertices. A cover mask records purchased singleton tests.
Weights and masses are in half units, mixed test costs in quarter units.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from math import comb
from operator import or_


def graphs(n):
    """One representative of every orbit of simple graphs under relabeling."""
    pairs = list(combinations(range(n), 2))
    seen = set()
    for flags in product((0, 1), repeat=len(pairs)):
        edges = tuple(e for e, flag in zip(pairs, flags) if flag)
        if edges not in seen:
            for p in permutations(range(n)):
                seen.add(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in edges)))
            yield edges
    assert len(seen) == 2**len(pairs)


def graph_data(n, edges):
    """Neighborhood masks and induced paths on five vertices, up to reversal."""
    nbr = [0] * n
    for u, v in edges:
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u
    paths = [p for p in permutations(range(n), 5) if p[0] < p[-1] and
             all(bool(nbr[p[i]] >> p[j] & 1) == (j == i + 1)
                 for i, j in combinations(range(5), 2))]
    return nbr, paths


def varying(family):
    return reduce(or_, (f ^ family[0] for f in family))


def paid_words(mass, inside, outside, classes, part, ref, bad, counts):
    """All word completions over all paid representatives of this one part."""
    active = varying(part)
    assert not (active & ~ref)
    words = set()
    for f in part:
        reserve = active & f
        fixed = ones = covered = 0
        for r, (block, members) in enumerate(classes.items()):
            if mass[members & ~reserve] >= 2:
                fixed |= 1 << r
                if not (block & ~f):
                    ones |= 1 << r
                    covered |= block
        length = bin(fixed).count("1")
        assert 2 * length <= mass[inside & ~reserve]
        paid = not (outside & f & ~covered)
        # A path can obstruct an exchange only inside the symmetric difference.
        blocked = any(not (path & ~(ref ^ f)) for path in bad)
        assert paid or blocked
        counts["blocked"] += blocked
        counts["reps"] += 1
        if paid:
            completions = {x for x in range(1 << len(classes)) if x & fixed == ones}
            assert len(completions) == 2 ** (len(classes) - length)
            words.update(completions)
            counts["partial"] += len(completions) > 1
    return words


def partition(nbr, mass, family, live, ref, sorted_graph, bad, counts):
    outside, inside = live & ~ref, live & ref
    budget = 2 ** (mass[inside] // 2)
    parts = defaultdict(list)
    for f in family:
        parts[outside & ~f].append(f)
    rows = [v for v in range(len(nbr)) if outside >> v & 1]
    yes = {v: {f for f in family if f >> v & 1} for v in rows}
    ordered = all(yes[u] <= yes[v] or yes[v] <= yes[u]
                  for u, v in combinations(rows, 2) if nbr[v] & nbr[u] & inside)
    assert not sorted_graph or ordered

    # Each distinct neighborhood on the outside is one binary coordinate.
    classes = defaultdict(int)
    for x, neighbors in enumerate(nbr):
        if inside >> x & 1:
            classes[neighbors & outside] |= 1 << x
    used = set()
    total = subtotal = 0
    for part in parts.values():
        cap = 2 ** (mass[varying(part) & part[0]] // 2)
        assert len(part) <= cap and len(part) < len(family)
        total += cap
        words = paid_words(mass, inside, outside, classes, part, ref, bad, counts)
        assert used.isdisjoint(words)
        used.update(words)
        if words:
            subtotal += cap
        counts["parts"] += 1
        counts["unpaid"] += not words
        counts["collision"] += len(part) > 1
    # This maximum paid subsum bounds every choice of paid parts.
    assert subtotal <= budget
    if not bad:
        assert subtotal == total
    # Also test the full sum empirically when neither certificate applies.
    assert total <= budget
    counts["references"] += 1
    counts["capacity"] += total
    counts["tight"] += total == budget
    counts["ordered"] += ordered
    counts["all_paid"] += subtotal == total
    counts["neither"] += not ordered and subtotal < total
    return [len(part) for part in parts.values()]


def check_families(nbr, mass, pure, sorted_graph, bad, counts):
    for k in range(2, len(pure) + 1):
        for family in combinations(pure, k):
            live = varying(family)
            sizes = []
            for ref in family:
                sizes.extend(partition(nbr, mass, family, live, ref, sorted_graph, bad, counts))
            # Count the same incidences directly via common references.
            for t in range(1, k + 1):
                lhs = sum(comb(size, t) for size in sizes)
                rhs = sum(not (varying(group) & ~ref)
                          for group in combinations(family, t) for ref in family)
                assert lhs == rhs
                counts["moments"] += 1
                counts["positive"] += t > 1 and lhs > 0
            counts["families"] += 1


def check_system(nbr, edges, paths, a, counts):
    mass = [0]
    for w in a:
        mass += [m + w for m in mass]
    # Once the singleton set is fixed, buy precisely the uncovered edges.
    costs = [2 * m + sum(a[u] * a[v] for u, v in edges if not ((f >> u | f >> v) & 1))
             for f, m in enumerate(mass)]
    best = min(costs)
    pure = [f for f, cost in enumerate(costs) if cost == best == 2 * mass[f]]
    bad = [sum(1 << v for v in p) for p in paths
           if a[p[2]] < 2 and min(a[p[0]], a[p[-1]]) < 2]
    common = any(all(path >> u & path >> v & 1 for path in bad) for u, v in edges)
    sorted_graph = all(min(mass[nbr[v] & ~nbr[u]], mass[nbr[u] & ~nbr[v]]) < 2
                       for u, v in combinations(range(len(a)), 2)
                       if not (nbr[u] >> v & 1) and nbr[u] & nbr[v])
    # Check the integer spectrum also on systems outside all sufficient conditions.
    assert len(pure) <= 2 ** (best // 4)
    counts["systems"] += 1
    counts["mixed"] += not pure
    counts["ties"] += len(pure) > 1
    counts["sorted"] += sorted_graph
    counts["path_free"] += not bad
    counts["common"] += bool(bad) and common
    counts["several"] += len(bad) >= 2 and common
    counts["other"] += bool(bad) and not common
    check_families(nbr, mass, pure, sorted_graph, bad, counts)
    return best, pure, bad


def grid(n, values, orbits):
    counts = Counter()
    for edges in graphs(n):
        nbr, paths = graph_data(n, edges)
        for a in product(values, repeat=n):
            check_system(nbr, edges, paths, a, counts)
    assert counts["systems"] == orbits * len(values)**n
    assert counts["path_free"] + counts["common"] + counts["other"] == counts["systems"]
    print(n, "vertices,", orbits, "graph classes, doubled weights", values)
    print("Systems", counts["systems"], "no pure optimum", counts["mixed"],
          "multiple pure optima", counts["ties"], "sorted neighborhoods", counts["sorted"])
    print("No light path", counts["path_free"], "light paths sharing an edge", counts["common"],
          "including multiple paths", counts["several"], "no common edge", counts["other"])
    print("Families", counts["families"], "references", counts["references"],
          "tight sums", counts["tight"], "ordered", counts["ordered"],
          "all parts paid", counts["all_paid"], "neither", counts["neither"])
    print("Parts", counts["parts"], "nonsingletons", counts["collision"],
          "unpaid", counts["unpaid"], "representatives", counts["reps"],
          "obstructed exchanges", counts["blocked"], "partial paid words", counts["partial"])
    print("Moment identities", counts["moments"], "positive above order one", counts["positive"])


def shared_edge():
    """The two light paths share an edge, yet a reference can fail both local tests."""
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5), (5, 6)]
    nbr, paths = graph_data(7, edges)
    counts = Counter()
    best, pure, bad = check_system(nbr, edges, paths, (1, 2, 1, 2, 2, 2, 2), counts)
    assert best == 12 and pure == [42, 45, 53, 77, 85]
    assert len(bad) == 2 and all(path & 3 == 3 for path in bad)
    assert counts["neither"] == 2
    print("Three arms, light paths", len(bad), "sharing edge 0-1, price", best // 4,
          "pure optima", len(pure), "family/reference pairs failing both tests", counts["neither"])


def six_symbols():
    """All unbought sets in KG(6,2), and every reference in its family of stars."""
    pairs = list(combinations(range(6), 2))
    nbr = [sum(1 << j for j, b in enumerate(pairs) if set(a).isdisjoint(b)) for a in pairs]
    stars = {sum(1 << j for j, b in enumerate(pairs) if i in b) for i in range(6)}
    edges = [0]
    for neighbors in nbr:
        edges += [e + bin(s & neighbors).count("1") for s, e in enumerate(edges)]
    sizes = [bin(s).count("1") for s in range(len(edges))]
    # At weight 1/3 the gain in ninths is 3 times the size less the internal edge count.
    assert max(3 * k - e for k, e in zip(sizes, edges)) == 15
    assert {s for s, e in enumerate(edges) if not e and sizes[s] == 5} == stars
    for ref in stars:
        u = [i for i in range(15) if ref >> i & 1]
        assert len({ref & star for star in stars}) == 6
        assert len({d & ref for i, d in enumerate(nbr) if i not in u}) == 10
        pos = {i: {s for s in stars if not (s >> i & 1)} for i in u}
        for i, j in combinations(u, 2):
            assert nbr[i] & nbr[j] and pos[i] - pos[j] and pos[j] - pos[i]
    print("KG(6,2) unbought sets", len(edges), "maximum gain in ninths", 15,
          "stars", len(stars), "references failing both criteria", len(stars))


def two_weightings():
    """Compare diagonal and uniform weights at the same price. Use exact doubled weights."""
    edges = [(i, j) for i, j in combinations(range(9), 2)
             if i // 3 != j // 3 and i % 3 != j % 3]
    nbr, paths = graph_data(9, edges)
    lines = {(1 << 9) - 1 - sum(1 << i for i in range(9) if coord(i) == k)
             for coord in (lambda i: i // 3, lambda i: i % 3) for k in range(3)}
    diagonal = [Fraction(12, 7) if i % 4 == 0 else 2 for i in range(9)]
    uniform = [Fraction(40, 21)] * 9
    for name, a, failures in (("diagonal", diagonal, 0), ("uniform", uniform, 6)):
        best, pure, bad = check_system(nbr, edges, paths, a, Counter())
        assert best == Fraction(160, 7) and set(pure) == lines
        assert len(paths) == 36 and len(bad) == 6 * failures
        mass = [0]
        for w in a:
            mass += [m + w for m in mass]
        counts = Counter()
        for ref in pure:
            sizes = partition(nbr, mass, pure, varying(pure), ref, False, bad, counts)
            assert sorted(sizes) == [1, 1, 1, 1, 2]
        assert counts["ordered"] == 0
        assert counts["unpaid"] == counts["neither"] == failures
        assert counts["capacity"] == 6 * 8
        print("Array", name, "price", best / 4, "optima", len(pure), "marked paths", len(bad),
              "full-family references failing both criteria", failures)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    grid(5, (1, 2, 3), 34)
    grid(6, (1, 2), 156)
    shared_edge()
    six_symbols()
    two_weightings()
    print("PASS")
