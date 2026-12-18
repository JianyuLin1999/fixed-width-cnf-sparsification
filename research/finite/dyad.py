"""Small rank-two calculations using integers throughout.

Weights are a_i / d.  Base b means t = d log b.  The probability of
missing a vertex is b ** (-a_i).  The asymptotic assertions do not
depend on this finite check.
"""

from itertools import combinations, permutations, product
from math import prod


def representatives(n):
    """One representative of each unlabelled simple graph on n vertices."""
    pairs = list(combinations(range(n), 2))
    changes = [
        [1 << pairs.index(tuple(sorted((perm[i], perm[j])))) for i, j in pairs]
        for perm in permutations(range(n))
    ]
    visited = set()
    for mask in range(1 << len(pairs)):
        if mask in visited:
            continue
        present = [k for k in range(len(pairs)) if mask >> k & 1]
        orbit = {sum(remap[k] for k in present) for remap in changes}
        visited.update(orbit)
        yield tuple(pairs[k] for k in present), len(orbit)
    assert len(visited) == 1 << len(pairs)


def trials(edges, weights, d, bases):
    n = len(weights)
    total = sum(weights)
    masks = range(1 << n)
    vertex = [sum(a for i, a in enumerate(weights) if mask >> i & 1) for mask in masks]
    # A choice of uncharged sites U pays vertices outside U and all edges in U.
    pair = [sum(weights[i] * weights[j] for i, j in edges
                if mask >> i & 1 and mask >> j & 1) for mask in masks]
    prices = [d * (total - vertex[u]) + pair[u] for u in masks]
    price = min(prices)
    legal = [u for u in masks if pair[u] == 0]
    cheapest = min(d * (total - vertex[u]) for u in legal)
    assert 0 <= price <= cheapest
    equals = sum(prices[u] == price for u in legal)
    # This counts minimum vertex covers only when they match the test price.
    assert equals ** (d * d) <= 2 ** price
    neighbors = [sum(1 << j for j in range(n) if (i, j) in edges or (j, i) in edges)
                 for i in range(n)]
    blocked = {u: sum(1 << i for i, nb in enumerate(neighbors) if u & nb) for u in legal}
    for b in bases:
        # Unnormalised numerators have common denominator b^total.
        law = {u: prod(b**a - 1 for i, a in enumerate(weights) if u >> i & 1) for u in legal}
        Z = sum(law.values())
        P = sum(law[u] * vertex[blocked[u]] for u in legal)
        A = sum(law[u] * prices[(1 << n) - 1 - blocked[u]] for u in legal)
        assert A >= price * Z
        assert A >= d * P
        # Exact derivative D' via differentiation of a one-variable polynomial.
        D = sum(w * (total - vertex[u]) for u, w in law.items())
        D -= sum(w // (b**a - 1) * a for u, w in law.items()
                 for i, a in enumerate(weights) if u >> i & 1)
        assert D == P
        # The stronger finite-intensity comparison below is exploratory.
        # The proof of the asymptotic bound does not assert this inequality.
        assert Z**(d*d) * b**(2*d*price) <= b**(total*d*d) * (2*b**d - 1)**price
    return price, cheapest, equals


def run(n, grid, d, bases):
    graphs = families = equal = strict_gap = above_one = 0
    count = 0
    high = 0
    for edges, orbit in representatives(n):
        graphs += 1
        count += orbit
        for weights in product(grid, repeat=n):
            price, cheapest, equals = trials(edges, weights, d, bases)
            high = max(high, price)
            equal += price > 0 and equals ** (d*d) == 2 ** price
            strict_gap += price < cheapest
            above_one += price > d*d
            families += orbit
    assert count == 2 ** (n * (n - 1) // 2)
    assert families == count * len(grid)**n
    print("vertices", n, "numerators", grid, "denominator", d, "bases", bases)
    print("graph representatives", graphs, "weight assignments checked", graphs * len(grid)**n)
    print("labelled weighted graphs represented", families)
    print("price > 1", above_one, "maximum price numerator", high, "denominator", d*d)
    print("price below vertex-cover cost", strict_gap, "positive-price count equality", equal)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    run(4, (1, 2, 3, 4), 3, (2, 5, 11))
    run(5, (1, 2, 3), 2, (2, 7))
    print("PASS")
