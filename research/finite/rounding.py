"""Exact finite checks for merging colors and rounding at the original prices."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, prod

from restriction import bits, integral, tests


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for c in range(max(p, default=-1) + 2):
            yield p + (c,)


@lru_cache(None)
def score(t, colors, k):
    used = {colors[v] for v in bits(t)}
    if any(c in used and not t >> v & 1 for v, c in enumerate(colors)):
        return Q(0)
    j = len(used) - 1
    return Q(factorial(j), (16 * t.bit_count() * k**2) ** j)


@lru_cache(None)
def change(t, colors, k, s):
    old = score(t, colors, k)
    return sum(
        score(t, tuple(colors[i] if c == colors[j] else c for c in colors), k) - old
        for i, j in product(bits(s), repeat=2)
    )


def potential(n, b, k, stats):
    # For this check, admit equality on all proper nonempty subsets.
    groups = {}
    for t in range(1, 1 << n):
        def mass(u):
            return sum(w for s, w in b.items() if (s & t) and s & t & ~u == 0)

        m = t.bit_count()
        if mass(t) < 2 * m - 1:
            continue
        if any(mass(u) > 2 * u.bit_count() - 1 for u in tests(t) if u != t):
            continue
        groups.setdefault(m, {})[t] = Q(mass(t), 2)
    for m, ts in groups.items():
        assert len(ts) <= (144 * k**5) ** m * Q(sum(b.values()), 2)
        for colors in partitions(n):
            captured = 0
            for t, touch in ts.items():
                stats["changes"] += 1
                value = score(t, colors, k)
                drift = sum(w * change(t, colors, k, s) for s, w in b.items()) / 2
                if value == 1:
                    assert captured & t == 0
                    captured |= t
                    drift += (k**2 + 2) * touch
                assert m * value <= drift


def sample(q, b, stats, enumerate_draws=False):
    # Integer coefficients represent twice the weight. This gives rational
    # probabilities of missing a test, even though the time uses a logarithm.
    n = len(q)
    w = (1 << n) - 1
    k = max((s.bit_count() for s in b), default=1)
    base = 288 * k**6
    support = sorted(b)
    p = [x / (k + x) for x in q]
    wt = [prod((q[v] for v in bits(s)), start=Q(1)) for s in range(w + 1)]
    prob = [
        prod(x if s >> i & 1 else 1 - x for i, x in enumerate(p))
        for s in range(w + 1)
    ]
    assert sum(prob) == 1
    targets = tuple(
        e for e in tests(w)
        if sum(c for s, c in b.items() if s & ~e == 0) >= 2 * e.bit_count() - 1
    )
    potential(n, b, k, stats)
    budget = sum(wt[s] * Q(c, 2) for s, c in b.items())
    first = second = third = 0
    moves = set()
    for x in range(w + 1):
        stats["samples"] += 1
        hot = {1 << v for s in b if s & ~x == 0 for v in bits(s)}
        first += prob[x] * sum(wt[j] for j in hot)
        proj = {s: s & ~x for s in b}
        miss = {s: Q(1, base ** b[s]) for s in b}
        buy = sum(wt[proj[s]] * (1 - miss[s]) for s in support)
        second += prob[x] * buy
        dense = {
            t: sum(c for s, c in b.items() if proj[s] and proj[s] & ~t == 0)
            for t in tests(w & ~x)
        }
        dense = {t: c for t, c in dense.items() if c >= 2 * t.bit_count() - 1}
        demand = {t for t in dense if not any(a != t and a & ~t == 0 for a in dense)}
        for e in targets:
            assert any(s & ~e == 0 for s in hot | demand)
        charge = 0
        for t in demand:
            y, j = x | t, t.bit_count()
            assert prob[x] * wt[t] == prob[y] * k**j
            assert (y, t) not in moves
            moves.add((y, t))
            stats["moves"] += 1
            stats["wide"] += j > k
            charge += wt[t] * Q(1, base ** dense[t])
        third += prob[x] * charge
        if enumerate_draws:
            avg = 0
            for code in range(1 << len(b)):
                stats["draws"] += 1
                g = {support[i] for i in bits(code)}
                chance = prod(1 - miss[s] if s in g else miss[s] for s in b)
                chosen = {proj[s] for s in g} - {0}
                left = {t for t in demand if not any(s & ~t == 0 for s in chosen)}
                answer = hot | chosen | left
                assert all(any(s & ~e == 0 for s in answer) for e in targets)
                avg += chance * (sum(wt[proj[s]] for s in g) + sum(wt[t] for t in left))
            assert avg == buy + charge

    back = set()
    for y in range(w + 1):
        for t in tests(y):
            def trace(u):
                return sum(c for s, c in b.items()
                           if s & ~y == 0 and (s & t) and s & t & ~u == 0)

            if trace(t) >= 2 * t.bit_count() - 1 and all(
                trace(u) < 2 * u.bit_count() - 1 for u in tests(t) if u != t
            ):
                back.add((y, t))
    assert moves == back
    assert first <= 4 * budget and third <= budget
    # Every positive weight here is at least 1/2. Selection costs
    # at most twice the projected fractional value, before averaging.
    assert second <= 6 * budget
    assert integral(q)(targets) <= first + second + third
    stats["instances"] += 1


def absence_cost(numerators, denominator):
    """Return common-denominator masses of all subsets of the ground set."""
    return [prod(b if x & (1 << i) else denominator - b
                 for i, b in enumerate(numerators))
            for x in range(1 << len(numerators))]


def fractional_events():
    """Six half-weight events, including repeats, with exact probabilities."""
    sets = range(8)
    edges = range(1, 8)
    systems = [()]
    for e in edges:
        systems += [h + (e,) for h in systems
                    if all(e & f != f and e & f != e for f in h)]
    assert len(systems) == 19
    vote = [tuple(int(any(x & e == e for e in h)) for x in sets) for h in systems]
    checks = 0
    for ps in [(1, 3, 6), (0, 2, 5)]:
        weights = absence_cost(ps, 7)
        z = [sum(w for w, hit in zip(weights, row) if not hit) for row in vote]
        assert z[0] == sum(weights) == 7**3
        for choice in combinations_with_replacement(range(len(systems)), 6):
            targets = [e for e in edges if sum(vote[i][e] for i in choice) >= 2 * e.bit_count()]
            left = sum(weights[x] for x in sets if not any(e & x == e for e in targets))
            # Square to remove the half powers in the product comparison.
            assert left**2 * z[0]**4 >= prod(z[i] for i in choice)
            checks += 1
    print("Fractional event comparisons", checks)


def word_example(r, m, missed):
    """Exhaust all candidate independent sets and all coordinate slices."""
    words = list(product(range(r), repeat=m))
    n = len(words)
    zero = [sum(1 << i for i, w in enumerate(words) if w[j] == 0) for j in range(m)]
    assert all(r * mask.bit_count() == n for mask in zero)
    h = [x for x in range(1, 1 << n)
         if x.bit_count() <= r and sum(not (x & mask) for mask in zero) <= missed]
    parts = [[e for e in h if e & mask] for mask in zero]
    assert min(sum(e in g for g in parts) for e in h) == m - missed
    weights = absence_cost([1] * n, 3)
    total = sum(weights)
    safe = [x for x in range(1 << n) if not any(e & x == e for e in h)]
    alpha = max(x.bit_count() for x in safe)
    assert alpha * missed**2 <= r**2 * m * n
    z = sum(weights[x] for x in safe)
    values = [sum(w for x, w in enumerate(weights) if not any(e & x == e for e in g))
              for g in parts]
    assert all(u * 3**(n // r) >= total * 2**(n // r) for u in values)
    assert z**(m - missed) * total**(r * m - m + missed) >= prod(values)**r
    print("Words", r, m, missed, "edges", len(h), "alpha", alpha, "avoidance", Q(z, total))


def run():
    stats = Counter()
    for w in product(range(3), repeat=7):
        b = {s: c for s, c in enumerate(w, 1) if c}
        sample((Q(2, 3), Q(5, 4), Q(1, 5)), b, stats)
    for q in [(Q(0), Q(1, 3), Q(4, 3), Q(7, 5)), (Q(1, 7),) * 4]:
        for b in [
            {3: 2, 6: 2, 12: 2, 9: 2},
            {1: 1, 2: 2, 3: 7, 5: 3, 7: 1, 9: 2, 10: 1, 12: 2, 15: 1},
            {3: 1, 5: 1, 6: 1, 9: 1, 10: 1, 12: 1, 14: 1},
        ]:
            sample(q, b, stats, enumerate_draws=True)
    assert stats["wide"]
    print("Weight and price instances", stats["instances"])
    print("Changes under color merging", stats["changes"])
    print("Samples, transfers, transfers above test width",
          stats["samples"], stats["moves"], stats["wide"])
    print("Second samples inspected separately", stats["draws"])
    checked = 0
    for n in range(1, 7):
        for t in (Q(1, 7), Q(3, 5), Q(1)):
            cost = integral((t,) * n)
            for r in range(1, n + 1):
                edges = tuple(e for e in tests((1 << n) - 1) if e.bit_count() == r)
                assert n * t - r + 1 <= cost(edges) <= (n - r + 1) * t
                checked += 1
    print("Complete families with constant prices", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    run()
    fractional_events()
    for args in [(2, 3, 1), (2, 4, 1), (2, 4, 2), (3, 2, 1)]:
        word_example(*args)
