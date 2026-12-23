"""Independent checks of random prices and of the center construction.

All arithmetic is exact. The large example uses enclosing integer intervals.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod

from restriction import bits, integral


def joint():
    """One price can fall at a time. The four prices are dependent."""
    u = (1, 2, 1, 2)
    states = [
        (F(1 if i < 4 else 96, 100), tuple(w + (2 if v != i else -1) for v, w in enumerate(u)))
        for i in range(5)
    ]
    beta = F(1, 8)
    assert 4 * beta * (1 + beta) ** 4 <= 1
    for s in range(16):
        q = sum(p * F(4) ** sum(u[v] - w[v] for v in bits(s)) for p, w in states)
        assert q <= beta ** s.bit_count()
    base = integral(u)
    solvers = [(p, integral(w)) for p, w in states]
    for code in range(1 << 15):
        h = tuple(i + 1 for i in bits(code))
        mu = base(h)
        mgf = sum(p * F(4) ** (mu - solver(h)) for p, solver in solvers)
        assert isinstance(mgf, F) and mgf <= 1
    print("Dependent prices, 16 joint moment bounds and 32768 exponential inequalities")


def family(n, k, b):
    # Label u (numbered from one) receives u*b points. An edge may
    # choose different labels at different centers, of total at most k.
    def block(i, s):
        offset = (i * (k * (k + 1) // 2) + s * (s + 1) // 2) * b
        return ((1 << ((s + 1) * b)) - 1) << (n + offset)

    edges = set()
    for charges in product(range(k + 1), repeat=n):
        if sum(charges) <= k:
            edges.add(sum(block(i, s - 1) if s else 1 << i for i, s in enumerate(charges)))
    assert len(edges) == comb(n + k, k)
    return tuple(sorted(edges)), block


def hit_dp(edges):
    # With integer nonnegative prices, any test can be replaced by a
    # singleton of no greater price. Enumerate the inclusion-minimal hits.
    @lru_cache(None)
    def hits(h):
        if not h:
            return (0,)
        choices = {
            (1 << i) | s
            for i in bits(h[0])
            for s in hits(tuple(e for e in h if not e >> i & 1))
        }
        return tuple(u for u in choices if not any(v != u and v & u == v for v in choices))

    return tuple(tuple(bits(u)) for u in hits(edges))


def enumerate_cost(n, k, b, m):
    edges, block = family(n, k, b)
    covers = hit_dp(edges)
    assert min(map(len, covers)) == k + 1
    assert max(e.bit_count() for e in edges) <= n + k * b
    blocks = [[tuple(bits(block(i, s))) for s in range(k)] for i in range(n)]
    total = 0
    none = 0
    size = n * (k * (k + 1) // 2 * b + 1)
    for w in product(range(m + 1), repeat=size):
        z = prod(comb(m, j) for j in w)
        t = min(sum(w[i] for i in c) for c in covers)
        cap = sum(sorted(w[:n])[: k + 1])
        assert t <= cap
        lows = [[min(w[i] for i in group) for group in row] for row in blocks]
        trigger = any(w[i] <= 1 and not any(lows[i]) for i in range(n))
        if trigger:
            assert t <= 1
        else:
            none += z
        if k == 1:
            assert t == min(cap, min(w[i] + lows[i][0] for i in range(n)))
        total += t * z
    denominator = 2 ** (m * size)
    empty = F(1, 2**m)
    loss = prod(1 - (1 - empty) ** (i * b) for i in range(1, k + 1))
    top = 1 - (1 - empty) ** (k * b)
    assert loss >= prod(F(i, k) * top for i in range(1, k + 1))
    success = F(1 + m, 2**m) * loss
    assert F(none, denominator) == (1 - success) ** n
    result = F(total, denominator)
    print("n k b m", n, k, b, m, "price vectors", (m + 1) ** size, "mean", result)
    return result


# A nonnegative value in [lo / UNIT, hi / UNIT]. Rounding after each
# multiplication keeps the numbers small, even with billions of rows.
UNIT = 1 << 128


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(c, a):
    assert c >= 0
    return c * a[0], c * a[1]


def times(a, b):
    return a[0] * b[0] // UNIT, (a[1] * b[1] + UNIT - 1) // UNIT


def power(a, n):
    t = UNIT, UNIT
    while n:
        if n & 1:
            t = times(a, t)
        a = times(a, a)
        n //= 2
    return t


def interval_mean(n, b, m):
    # For k = 1 the price is the minimum of the two cheapest centers'
    # sum and all sums of a center and its cheapest leaf.
    assert 2 <= n and 1 <= b and 1 <= m <= 128
    p = [comb(m, i) * (UNIT >> m) for i in range(m + 1)]
    z = 0, 0
    tails = [power((sum(p[i:]),) * 2, b) for i in range(m + 1)]
    total = z
    for h in range(1, 2 * m + 1):
        # Price >= h needs every center-leaf sum >= h. At most one
        # center may be below h/2. If its price is i, the rest pay >= h-i.
        a = [times((p[i],) * 2, tails[max(0, h - i)]) if h - i <= m else z
             for i in range(m + 1)]
        greater = [z] * (m + 2)
        for i in reversed(range(m + 1)):
            greater[i] = plus(a[i], greater[i + 1])
        split = (h + 1) // 2
        total = plus(total, power(greater[split], n))
        for i in range(max(0, h - m), split):
            other = power(greater[h - i], n - 1)
            total = plus(total, scale(n, times(a[i], other)))
    return tuple(F(a, UNIT) for a in total)


def strict_gap():
    m = 20
    n = b = 2**18
    r = 2 * n
    lo, hi = interval_mean(n, b, m)
    # A single base edge of size r costs at least 1/x whenever all rows
    # are nonempty and x <= 1. Its threshold is at least this probability.
    live = UNIT - (UNIT >> m)
    lower, upper = power((live, live), r)
    assert F(594064, 10**6) < lo / 2 <= hi / 2 < F(594065, 10**6)
    assert F(606530, 10**6) < F(lower, UNIT) <= F(upper, UNIT) < F(606531, 10**6)
    print("m = 20 and rank bound 524288")
    print("Mean center cost divided by two in (0.594064, 0.594065)")
    print("All rows of the single edge live with probability in (0.606530, 0.606531)")
    print("At reciprocal price 3/5 the single edge passes and the center family fails")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    joint()
    for args in ((2, 1, 2, 2), (3, 1, 2, 2), (3, 2, 1, 1)):
        n, k, b, m = args
        mean = enumerate_cost(*args)
        if k == 1:
            lo, hi = interval_mean(n, b, m)
            assert lo == mean == hi
    strict_gap()
    print("PASS")
