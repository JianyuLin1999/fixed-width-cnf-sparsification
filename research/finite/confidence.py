"""Stress-test optimal covers and exclusive links on four points.

Every cover with positive prices can be pruned to an antichain without
raising the price. Enumerate all such covers, including ties. The scale
factor 7/5 is from the proof of Precision.sharp_tail. The tests here are
exact rational calculations and do not establish the asymptotic bound.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

vertices = range(4)
points = tuple(1 << i for i in vertices)
tests = range(1, 16)
families = [()]
for x in tests:
    families += [h + (x,) for h in families if all(x & y != y for y in h)]
assert len(families) == 167


@cache
def covers(h):
    return tuple(g for g in families if all(any(e & s == s for s in g) for e in h))


def run():
    b = Q(7, 5)
    optima = links = blocked = ties = 0
    for w in product((Q(1, 4), Q(2, 3), Q(3, 2)), repeat=4):
        costs = {s: prod(w[i] for i in vertices if points[i] & s) for s in tests}
        inflated = {s: costs[s] * b ** s.bit_count() for s in tests}
        base = {g: sum(costs[s] for s in g) for g in families}
        raised = {g: sum(inflated[s] for s in g) for g in families}
        tau = {h: min(base[g] for g in covers(h)) for h in families}
        scaled = {h: min(raised[g] for g in covers(h)) for h in families}
        for h in families:
            best = [g for g in covers(h) if scaled[h] == raised[g]]
            ties += len(best) > 1
            for g in best:
                optima += 1
                sites = tuple(s for s in g if s in points)
                S = sum(sites)
                outside = tuple(e for e in h if not e & S)
                assert tau[h] <= base[sites] + tau[outside]
                assert scaled[h] == raised[sites] + scaled[outside]
                assert scaled[outside] >= b * b * tau[outside]
                for v in sites:
                    link = tuple(e ^ v for e in h if e & S == v)
                    assert link and all((s & S) == 0 for s in link)
                    if 0 in link:
                        blocked += 1
                    else:
                        links += 1
                        assert scaled[link] >= 1
    print(
        "families",
        len(families),
        "profiles",
        3**4,
        "optima",
        optima,
        "nonunique",
        ties,
        "priced links",
        links,
        "empty-edge links",
        blocked,
    )
    assert links and blocked and ties


if __name__ == "__main__":
    run()
