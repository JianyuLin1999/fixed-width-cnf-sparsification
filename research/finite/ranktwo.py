"""Exact finite checks for the rank-two avoidance, cover counts and stability.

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


def target_costs(a, kept, pairs):
    """Enumerate disjoint bipartite targets on four sites. All costs are scaled by 4."""
    # Zero is isolated. Opposite signs of the same label form a block.
    # A block with an empty side cannot improve on isolated vertices.
    values = [(0, 1, -1, 2, -2) if kept >> i & 1 else (0,) for i in range(4)]
    penalties = {}
    for labels in product(*values):
        target = sum(1 << k for k, (i, j) in enumerate(pairs)
                     if labels[i] and labels[i] == -labels[j])
        skew = 0
        for label in (1, 2):
            x = sum(w for w, h in zip(a, labels) if h == label)
            y = sum(w for w, h in zip(a, labels) if h == -label)
            skew += x * abs(2 - y) + y * abs(2 - x)
        penalties[target] = min(penalties.get(target, skew), skew)
    return tuple(penalties.items())


def layout_costs(mass, edges, forced, cuts):
    """Independently minimize over the four recursive moves on every subset."""
    best = [0]
    for s in range(1, 16):
        value = 2 * mass[s]  # erase all
        free = not (s & forced)
        if free:
            value = min(value, 2 * edges[s])  # clear
        for u, v in cuts[s]:
            x, y = mass[u], mass[v]
            cross = edges[s] - edges[u] - edges[v]
            value = min(value, 2 * x + best[v], best[u] + best[v] + 2 * cross)
            if free:
                block = 2 * (edges[s] + x*y - 2*cross) + x * abs(2-y) + y * abs(2-x)
                value = min(value, block)
        best.append(value)
    return best


def repairs():
    """Every four-site system with weights in {1/2, 1, 3/2}, at t = 2 log(2)."""
    pairs = tuple(combinations(range(4), 2))
    subsets = range(16)
    cuts = [[(u, s ^ u) for u in range(1, s) if u & s == u] for s in subsets]
    induced = [sum(1 << k for k, (i, j) in enumerate(pairs)
                   if s >> i & 1 and s >> j & 1) for s in subsets]
    allowed = [[s for s in subsets if not (s & f)] for f in subsets]
    total = positive = need_erase = need_block = 0
    # Both cost and rho are in quarter units. Raising the count bound
    # to the power 288 clears the denominator 4 * 72.
    count_powers = [n**288 for n in range(17)]
    pure = Counter()
    sharp = sharp_positive = 0
    for a in product((1, 2, 3), repeat=4):
        mass = mass_table(a)
        loops = mass_table([x*x for x in a])
        odds = legal_weights(a, 2)
        changes = mass_table([a[i]*a[j] for i, j in pairs])
        targets = [target_costs(a, s, pairs) for s in subsets]
        for graph in range(64):
            kept = [graph & h for h in induced]
            edges = [changes[g] for g in kept]
            # First erase every site outside s. Then pay for the symmetric
            # difference with the target on s, in both directions, and skew.
            normal = [
                2*mass[15 ^ s] + min(2*changes[g ^ kept[s]] + fee for g, fee in targets[s])
                for s in subsets
            ]
            for forced, valid in enumerate(allowed):
                best = layout_costs(mass, edges, forced, cuts)
                rho = best[15]
                assert rho == min(normal[s] for s in valid)
                # Project to s, counting a singleton once and a pair twice.
                for s in subsets:
                    assert best[s] + 2*edges[s] + loops[s & forced] <= (
                        rho + 2*edges[15] + loops[forced])
                    assert rho <= best[s] + 2*mass[15 ^ s]
                cost = min(2*mass[15 ^ s] + edges[s] for s in valid)
                # A pure cover buys exactly the vertices outside a legal s.
                # It must attain the minimum over all tests, including pairs.
                legal = [s for s in valid if not edges[s]]
                n = sum(2*mass[15 ^ s] == cost for s in legal)
                pure[n] += 1
                exponent = 72*cost - rho
                assert exponent >= 0
                bound = 1 << exponent
                assert count_powers[n] <= bound
                equality = count_powers[n] == bound
                assert equality == (rho == 0)
                sharp += equality
                sharp_positive += equality and cost > 0
                survival = sum(odds[s] for s in legal)
                # R = ((7/16)^tau / Z)^4. On this grid test the stronger
                # bounds rho/16 <= log2(R) <= 8*rho, with rho scaled by 4.
                num = 7**cost * 2**(4*sum(a))
                den = 16**cost * survival**4
                assert (rho == 0) == (num == den)
                assert num**16 >= den**16 * 2**rho
                assert num <= den * 2**(8*rho)
                positive += rho > 0
                need_erase += not forced and rho < normal[15]
                need_block += rho < min(2*mass[15 ^ s] + 2*edges[s] for s in valid)
                total += 1
    print("repair systems", total, "positive charge", positive,
          "erasure needed without singletons", need_erase, "block needed", need_block)
    print("pure optimum counts", " | ".join(f"n={n} {pure[n]}" for n in sorted(pure)))
    print("count comparisons", total, "positive", total - pure[0], "zero", pure[0],
          "sharp", sharp, "sharp at positive price", sharp_positive)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    occupied()
    systems(4, 3, (1, 2, 3, 4), range(16))
    systems(5, 2, (1, 2, 3), (0,))
    repairs()
    print("PASS")
