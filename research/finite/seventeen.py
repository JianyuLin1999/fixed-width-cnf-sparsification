"""Local incidence checks for the seventeen-label bound.

A cube label is an integer from 0 to 7. Sides are ordered by bit, least
significant first, with the three zero sides before the three one sides.
A trace pays a marked test if it lies in the side and contains the mark.

The proof supplies the permitted trace shapes, the mass bounds and the
reduction to these local systems. This checks the finite counts in those
systems, without enumerating weighted families on seventeen labels.
"""

from itertools import combinations, product


def subsets(q, sizes):
    return [frozenset(s) for r in sizes for s in combinations(q, r)]


def sides(q):
    zero = [frozenset(x for x in q if not x & bit) for bit in (1, 2, 4)]
    return zero + [q - a for a in zero]


def weight(x):
    return bin(x).count("1")


def load(trace, tests):
    return sum(trace <= a and j in trace for a, j in tests)


def six_endpoints():
    """Three balanced splits with distinct signatures omit opposite corners."""
    balanced = [q for q in subsets(range(8), [6]) if all(len(a) == 3 for a in sides(q))]
    assert len(balanced) == 4
    for q in balanced:
        x, y = set(range(8)) - q
        assert x ^ y == 7
    # Flipping bits sends the missing pair to 000 and 111.
    q = frozenset(range(1, 7))
    tests = [(a, j) for i, a in enumerate(sides(q)) for j in a
             if weight(j) == (1 if i < 3 else 2)]
    assert len(tests) == 12
    loads = [load(s, tests) for s in subsets(q, range(7))]
    assert max(loads) == 2
    print("Six labels, endpoint tests", len(tests), "traces", len(loads), "max load", max(loads))


def six_graphs():
    """After the weight argument, the support has no triangle and at least nine edges."""
    q = range(6)
    edges = list(combinations(q, 2))
    triangles = [frozenset(combinations(t, 2)) for t in combinations(q, 3)]
    graphs = subsets(edges, range(9, 16))
    free = {g for g in graphs if not any(t <= g for t in triangles)}
    grids = {frozenset((u, v) for u, v in edges if (u in a) != (v in a))
             for a in combinations(q, 3)}
    assert free == grids and len(free) == 10
    print("Six labels, graphs with at least nine edges", len(graphs),
          "triangle-free K3,3", len(free))


def seven_marks():
    """The three marked points represent all bit weights under coordinate permutations."""
    q = frozenset(range(7))
    halves = sides(q)
    singletons, pairs = subsets(q, [1]), subsets(q, [2])
    assert [len(a) for a in halves] == [4, 4, 4, 3, 3, 3]
    # Point w, price pair p and 7-p, one mark on each side.
    table = [(0, 1, (2, 4, 3, 5, 3, 4)),
             (1, 2, (4, 4, 0, 3, 2, 6)),
             (3, 1, (0, 4, 0, 5, 2, 4))]
    assert {weight(w) for w, _, _ in table} == {weight(w) for w in q}
    for w, p, marks in table:
        tests = list(zip(halves, marks))
        assert len(tests) == 6 and all(j in a for a, j in tests)
        pair = {p, 7 - p}
        assert len(pair) == 2 and pair <= q
        for s in singletons + pairs + halves:
            reserve = len(s) <= 2 and w in s
            assert load(s, tests) + reserve <= len(pair - s)
    # Every nonedge misses a point whose incident sides all meet the pair.
    # Its demand against the pair would have to come entirely from small traces.
    nonedges = [s for s in pairs if distance(s) > 1]
    for pair in nonedges:
        assert any(all(a & pair for a in halves if j in a) for j in q - pair)
    print("Seven labels, mark rows", len(table), "singletons", len(singletons),
          "pairs", len(pairs), "sides", len(halves), "nonedges", len(nonedges))


def distance(pair):
    x, y = pair
    return weight(x ^ y)


def eight_loss():
    """Each of two opposite intermediate points costs two units of unused capacity."""
    q = frozenset(range(8))
    halves = sides(q)
    tests = [(a, j) for a in halves for j in a]
    assert len(tests) == 24
    small = subsets(q, [1, 2])
    loss = {s: 8 - len(s) - load(s, tests) for s in small + halves}
    assert min(loss.values()) >= 0
    nonedges = [s for s in small if len(s) == 2 and distance(s) > 1]
    choices = checks = 0
    for pair in nonedges:
        x, y = pair
        d = weight(x ^ y)
        middle = [j for j in q - pair if weight(x ^ j) + weight(y ^ j) == d]
        targets = [t for t in subsets(middle, [2]) if distance(t) == d]
        assert len(targets) == 2 ** (d - 1) - 1
        for t in targets:
            choices += 1
            for s in loss:
                if not s & pair:
                    assert loss[s] >= 2 * len(s & t)
                    checks += 1
    assert (len(nonedges), choices) == (16, 24)
    print("Eight labels, nonedges", len(nonedges), "target pairs", choices, "loss checks", checks)


def corners(n):
    """Check the three tests at every corner with all its neighbors present."""
    q = frozenset(range(n))
    halves = sides(q)
    small = [s for s in subsets(q, [1, 2]) if len(s) == 1 or distance(s) == 1]
    anchors = [p for p in q if all(p ^ bit in q for bit in (1, 2, 4))]
    assert len(anchors) == (4 if n == 7 else 8)
    checks = replacements = 0
    for p in anchors:
        neighbors = {p ^ bit for bit in (1, 2, 4)}
        for j in neighbors:
            assert sum(p in a and j not in a for a in halves) == 1
        for s in small + halves:
            # Any witness through p excludes donors through p, even after replacement.
            reserve = len(s) <= 2 and 7 - p in s
            hits = 0 if p in s else len(s & neighbors)
            assert hits + reserve <= (p not in s)
            checks += 1
        # At an unmarked corner, only singletons and edges through p can
        # carry the outside label. Try every nonempty set of such traces.
        incident = [s for s in small if p in s]
        for family in subsets(incident, range(1, len(incident) + 1)):
            left = {j for j in neighbors if all(j in s for s in family)}
            assert len(left) <= 1
            j = next(iter(left), p)
            assert all(j in s for s in family)
            assert sum(p in a and j in a for a in halves) >= 2
            replacements += 1

    # The outside label marks at most one side per coordinate. On seven
    # labels we seek a missed corner only when at most one zero side is marked.
    patterns = 0
    for flags in product((0, 1), repeat=6):
        marked = [a for a, flag in zip(halves, flags) if flag]
        if any(q - a in marked for a in marked):
            continue
        if n == 7 and sum(flags[:3]) >= 2:
            continue
        assert any(all(p not in a for a in marked) for p in anchors)
        patterns += 1
    assert patterns == (20 if n == 7 else 27)
    print(n, "labels, anchors", len(anchors), "donor checks", checks,
          "replacement families", replacements, "side patterns", patterns)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    six_endpoints()
    six_graphs()
    seven_marks()
    eight_loss()
    corners(7)
    corners(8)
    print("PASS")
