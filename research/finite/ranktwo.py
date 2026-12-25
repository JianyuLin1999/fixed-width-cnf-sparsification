"""Exact finite checks for the rank-two bound, equality and local comparison.

All probabilities are evaluated at t = d log(b) with vertex prices a_i/d.
No logarithm or floating-point calculation is needed.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def mass_table(a):
    return [sum(x for i, x in enumerate(a) if s >> i & 1) for s in range(1 << len(a))]


def legal_weights(a, b):
    # Multiply sample probabilities by b ** sum(a).
    return [prod(b**x - 1 for i, x in enumerate(a) if s >> i & 1) for s in range(1 << len(a))]


def downsets(n):
    """Nonempty downward closed families on n coordinates, as sets of masks."""
    if n == 0:
        yield {0}
        return
    low = tuple(downsets(n - 1))
    for family in low:
        yield family
        for upper in low:
            if upper <= family:
                yield family | {x | (1 << (n - 1)) for x in upper}


def occupied():
    systems = tuple(downsets(4))
    assert len(systems) == 167
    total = strict = 0
    for a, b in product(((1, 1, 1, 1), (1, 2, 3, 4)), (2, 5)):
        masses = mass_table(a)
        odds = legal_weights(a, b)
        fees = {m: Fraction(m, b**m - 1) for m in masses if m}
        for family in systems:
            free = {x: sum(1 << i for i in range(4) if (x | (1 << i)) in family)
                    for x in family}
            for s in range(16):
                left = right = 0
                for x, u in free.items():
                    m = masses[u & s]
                    if x & s:
                        assert m > 0
                        right += odds[x] * fees[m]
                    else:
                        left += odds[x] * m
                assert left <= right
                strict += left < right
                total += 1
    print("downsets", len(systems), "local comparisons", total, "strict", strict)


def blocks(adj, a, d):
    """Bipartition each component and check all cross edges and both sums."""
    unseen = set(range(len(a)))
    count = 0
    while unseen:
        v = unseen.pop()
        if not adj[v]:
            continue
        side = {v: 0}
        queue = [v]
        while queue:
            u = queue.pop()
            for i in adj[u]:
                if i not in side:
                    unseen.remove(i)
                    queue.append(i)
                    side[i] = 1 - side[u]
                elif side[i] == side[u]:
                    return None
        for j in (0, 1):
            left = {i for i in side if side[i] == j}
            if sum(a[i] for i in left) != d:
                return None
            if any(adj[i] != left for i in side if i not in left):
                return None
        count += 1
    return count


def check_distance(adj, a, d, cost, exact):
    """Clear denominators in the spectral estimate using walks, without matrices."""
    degree = [sum(a[j] for j in row) for row in adj]
    deviation = sum(a[i] * u * abs(d - u) for i, u in enumerate(degree))
    triangles = paths = 0
    for i, row in enumerate(adj):
        for j in row:
            triangles += a[i] * a[j] * sum(a[x] for x in row & adj[j])
            # x and y can coincide. A walk back to its starting vertex is open.
            paths += a[i] * a[j] * sum(a[x] * a[y] for x in row for y in adj[j] - adj[x])
    defects = d * (deviation + triangles) + paths
    assert (defects == 0) == exact
    rem = cost % (d*d)
    assert min(rem, d*d - rem) * d**3 <= 20 * (d + max(degree)) * defects


def systems(n, d, grid, singleton_masks):
    counts = Counter()
    pairs = list(combinations(range(n), 2))
    full = (1 << n) - 1
    for a in product(grid, repeat=n):
        masses = mass_table(a)
        tables = {b: legal_weights(a, b) for b in (2, 5)}
        for mask in range(1 << len(pairs)):
            adj = [set() for _ in a]
            internal = [0] * (1 << n)
            for k, (i, j) in enumerate(pairs):
                if mask >> k & 1:
                    adj[i].add(j)
                    adj[j].add(i)
                    edge = (1 << i) | (1 << j)
                    for s in range(1 << n):
                        if s & edge == edge:
                            internal[s] += a[i] * a[j]
            charges = [d * masses[full ^ s] + amount for s, amount in enumerate(internal)]
            count = blocks(adj, a, d)
            for forced in singleton_masks:
                allowed = [s for s in range(1 << n) if not s & forced]
                cost = min(charges[s] for s in allowed)
                legal = [s for s in allowed if internal[s] == 0]
                exact = forced == 0 and count is not None
                if exact:
                    assert count * d*d == cost
                if not forced:
                    check_distance(adj, a, d, cost, exact)
                counts["systems"] += 1
                counts["nonintegral price"] += cost % (d*d) != 0
                counts["equality at positive price"] += exact and cost > 0
                for b, table in tables.items():
                    numerator = sum(table[x] for x in legal)
                    left = numerator**(d*d) * b**(2*d*cost)
                    right = b**(sum(a)*d*d) * (2*b**d - 1)**cost
                    assert left <= right
                    assert (left == right) == exact
                    counts["comparisons"] += 1
    print("vertices", n, "singleton patterns", len(singleton_masks), "numerators", grid, "d", d)
    print(" | ".join(f"{k} {v}" for k, v in counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    occupied()
    systems(4, 3, (1, 2, 3, 4), range(16))
    systems(5, 2, (1, 2, 3), (0,))
    print("PASS")
