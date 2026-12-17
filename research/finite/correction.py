"""Independent finite checks of residuals and discounted optimal covers.

Run next to confidence.py, using Python 3.10 or later. Each vertex is a
bit. Sampling probabilities, weights and discounts are rational. The
sampling probabilities can be varied independently because the switching
identity only uses the odds of the product law.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod
from confidence import covers, families, points, tests, vertices


def core(h, y):
    contained = [e for e in h if e & y == e]
    if not contained:
        return 0
    common = y
    for e in contained:
        common &= e
    return common


def residuals(h, x):
    tail = {e & ~x for e in h}
    return {f for f in tail if not any(t != f and t & f == t for t in tail)}


def switches(w, p):
    probability = {
        x: prod((p[i] if v & x else 1 - p[i]) for i, v in enumerate(points))
        for x in range(16)
    }
    assert sum(probability.values()) == 1
    full = {s: prod(w[i] for i in vertices if points[i] & s) for s in tests}
    shifted = {
        s: prod(w[i] * (1 - p[i]) / p[i] for i in vertices if points[i] & s)
        for s in tests
    }
    total = 0
    for h in families:
        left = {f: Q(0) for f in tests}
        right = left.copy()
        for x, prob in probability.items():
            if not any(e & x == e for e in h):
                for f in residuals(h, x):
                    assert f and f & x == 0
                    left[f] += prob * full[f]
        for y, prob in probability.items():
            common = core(h, y)
            for f in tests:
                if common & f == f:
                    right[f] += prob * shifted[f]
        assert left == right
        total += len(left)
    return total


def discounted(w, alpha):
    costs = {s: prod(w[i] for i in vertices if points[i] & s) for s in tests}
    price = {g: sum(costs[s] for s in g) for g in families}
    tau = {h: min(price[g] for g in covers(h)) for h in families}
    adjusted = {
        g: price[g] - alpha * sum(costs[v] for v in g if v in points) for g in families
    }
    count = links = ties = 0
    for h in families:
        best = min(adjusted[g] for g in covers(h))
        opts = [g for g in covers(h) if adjusted[g] == best]
        ties += len(opts) > 1
        for g in opts:
            count += 1
            sites = tuple(v for v in g if v in points)
            s = sum(sites)
            outside = tuple(e for e in h if not e & s)
            assert tau[h] <= price[sites] + tau[outside]
            for v in sites:
                link = tuple(e ^ v for e in h if e & s == v)
                assert link and all(not (f & s) for f in link)
                if 0 not in link:
                    links += 1
                    assert tau[link] >= 1 - alpha
    return count, links, ties


def run():
    if not __debug__:
        raise SystemExit("Run without -O or -OO")
    checks = 0
    for w in product((Q(1, 3), Q(4, 3)), repeat=4):
        for p in [(Q(1, 2),) * 4, (Q(1, 5), Q(2, 5), Q(3, 5), Q(4, 5))]:
            checks += switches(w, p)
    print("individual test identities", checks)
    for alpha in (Q(0), Q(1, 3), Q(3, 4)):
        data = [
            discounted(w, alpha) for w in product((Q(1, 4), Q(2, 3), Q(3, 2)), repeat=4)
        ]
        count, links, ties = map(sum, zip(*data))
        assert links and count and ties
        print("discount", alpha, "optima", count, "priced links", links, "ties", ties)


if __name__ == "__main__":
    run()
