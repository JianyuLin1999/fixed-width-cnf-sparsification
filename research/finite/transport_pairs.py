"""Test prices, capacities and shape of the exponent using integers only.

All 3 by 3 incidence matrices are used. Weights within a part can be
sorted because every permutation of the matrix is in the test.
"""

from itertools import combinations_with_replacement, product
from math import prod


def transport(left, right, edges):
    """Use quarter units. Vertices 6 and 7 are the source and sink."""
    residual = [[0] * 8 for _ in range(8)]
    for i, a in enumerate(left):
        residual[6][i] = 2 * a
    for i, j in edges:
        residual[i][j + 3] = left[i] * right[j]
    for j, b in enumerate(right):
        residual[j + 3][7] = 2 * b
    while True:
        seen = {6: None}
        queue = [6]
        for v in queue:
            for u, capacity in enumerate(residual[v]):
                if capacity and u not in seen:
                    seen[u] = v
                    queue.append(u)
            if 7 in seen:
                break
        if 7 not in seen:
            break
        path, u = [], 7
        while u != 6:
            path.append((seen[u], u))
            u = seen[u]
        amount = min(residual[v][u] for v, u in path)
        for v, u in path:
            residual[v][u] -= amount
            residual[u][v] += amount
    return tuple(residual[7][3:6])


def subsets(weights, b):
    return [
        (mask, sum(a for i, a in enumerate(weights) if mask >> i & 1),
         prod(b**a - 1 for i, a in enumerate(weights) if mask >> i & 1))
        for mask in range(8)
    ]


def check():
    triples = list(combinations_with_replacement((1, 2, 3), 3))
    edges = list(product(range(3), repeat=2))
    base = 2
    large = base**6
    tested = partial = sharp = 0
    for left, right in product(triples, repeat=2):
        n = sum(left) + sum(right)
        data = []
        for b in (base, large):
            data.append([
                (sum(1 << k for k, (i, j) in enumerate(edges) if x >> i & 1 and y >> j & 1),
                 2 * (n - a - c), u * v)
                for x, a, u in subsets(left, b) for y, c, v in subsets(right, b)
            ])
        # The two sums are over all vertex masks. pair[m] is the full cost
        # of buying the edges in m at their product prices, in quarter units.
        pair = [0]
        for i, j in edges:
            pair += [v + left[i] * right[j] for v in pair]
        for mask in range(512):
            present = [edge for k, edge in enumerate(edges) if mask >> k & 1]
            loads = transport(left, right, present)
            price = min(c + pair[mask & induced] for induced, c, _ in data[0])
            assert price == sum(loads)
            tested += 1
            partial += any(0 < x < 2 * b for x, b in zip(loads, right))
            z, z_large = [sum(u for induced, _, u in rows if not mask & induced)
                          for rows in data]
            # Z = z / base**n and exp(-rateCurve(2, t)) =
            # (2*base**2 - 1)/base**4 at t = 2 log(base).
            lhs = z**4 * base**(4 * price)
            rhs = (2 * base**2 - 1)**price * base**(4 * n)
            assert lhs <= rhs
            sharp += bool(price and lhs == rhs)
            # At the second time, exp(-t * load_j / weight_j) is a
            # reciprocal integer for every j. Clear the half-weight powers.
            num, den = 1, 1
            for value, weight in zip(loads, right):
                assert 0 <= value <= 2 * weight
                d = base ** (6 * value // weight)
                num *= (d + large**2 - 1)**weight
                den *= (d * large**2)**weight
            assert z_large**2 * den <= num * large**(2 * n)
    print("All 512 incidence matrices, weights in {1/2, 1, 3/2} on both parts")
    print("Price, maximum flow, diagonal and column bounds:", tested)
    print("Flows with a partially filled column:", partial)
    print("Equality at positive price for t = 2 log(2):", sharp)


def six_cycle():
    # u = exp(-t/2). Coefficients indexed by increasing degree.
    from math import comb

    def avoid(edges, units):
        counts = [0] * (sum(units) + 1)
        for mask in range(1 << len(units)):
            if any(mask >> i & 1 and mask >> j & 1 for i, j in edges):
                continue
            poly = [1]
            for i, n in enumerate(units):
                if mask >> i & 1:
                    terms = poly + [0] * n
                    for k, c in enumerate(poly):
                        terms[k + n] -= c
                    poly = terms
                else:
                    poly = [0] * n + poly
            counts = [a + b for a, b in zip(counts, poly)]
        return counts

    a = avoid([(i, (i + 1) % 6) for i in range(6)], [1] * 6)
    b = avoid([(0, 1), (2, 3)], [2, 2, 1, 2])
    gap = [x - y for x, y in zip(a + [0], b)]
    assert gap == [0] * 4 + [(-1)**i * comb(3, i) for i in range(4)]
    print("Six-cycle minus two rectangular blocks at price 3/2: u^4 (1-u)^3")


if __name__ == "__main__":
    check()
    six_cycle()
