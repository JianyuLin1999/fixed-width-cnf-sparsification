"""Exact checks for minimal hitting sets, prime implicants and stability."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

from restriction import bits, tests


def minimal(rows, pool):
    hits = {r for r in pool if all(r & e for e in rows)}
    return {r for r in hits if all((r ^ (1 << i)) not in hits for i in bits(r))}


def nonuniform(stats):
    # Every antichain of possible rows on four vertices, including the empty
    # family and the single empty row. Try all greedy orders for the prices.
    n = 4
    subsets = range(1 << n)
    orders = tuple(permutations(range(n)))
    antichains = [
        rows for j in range(7) for rows in combinations(subsets, j)
        if all(e & f != e for e, f in combinations(rows, 2))
    ]
    assert len(antichains) == 168
    for p in ((Q(0), Q(1, 4), Q(1, 2), Q(1)), (Q(1, 5), Q(1, 3), Q(2, 3), Q(3, 5))):
        prob = [prod(t if x >> i & 1 else 1 - t for i, t in enumerate(p)) for x in subsets]
        assert sum(prob) == 1
        cap = [sum(prob[x] for x in subsets if x & s) for s in subsets]
        for rows in antichains:
            terms = sorted(minimal(rows, subsets))
            # All subfamilies test all nonnegative payoffs by thresholding.
            trade = []
            for m in range(1 << len(terms)):
                a = tuple(terms[i] for i in bits(m))
                chance = sum(prob[x] for x in subsets if any(x & r == r for r in a))
                trade.append((a, chance))
            allowed = {s for e in rows for s in tests(e)}
            prices = set()
            for order in orders:
                q = [Q(0)] * n
                for i in order:
                    q[i] = min(
                        (cap[s] - sum(q[j] for j in bits(s))
                         for s in allowed if s >> i & 1),
                        default=Q(0),
                    )
                prices.add(tuple(q))
            for q in sorted(prices):
                assert all(x >= 0 for x in q)
                assert all(sum(q[i] for i in bits(s)) <= cap[s] for s in allowed)
                weight = {r: prod(q[i] for i in bits(r)) for r in terms}
                for a, chance in trade:
                    assert sum(weight[r] for r in a) <= chance
                stats["prices"] += 1
                stats["payoffs"] += len(trade)


def opposite(t):
    return sum(1 << (i ^ 1) for i in bits(t))


def score(k, e, f):
    s = (e & f).bit_count()
    b = (opposite(e) & f).bit_count()
    return k*k - k*s - (e & ~f).bit_count() * (f & ~e).bit_count() + b


def packing(k, rows):
    choices = []
    for e, f in combinations_with_replacement(rows, 2):
        loss = score(k, e, f)
        assert 0 <= loss <= k*k
        if loss:
            choices.append((e | f, 1 + Q(loss, 5*k*k)))

    @lru_cache(None)
    def best(i, used):
        if i == len(choices):
            return Q(1)
        a = best(i + 1, used)
        s, w = choices[i]
        if s & used:
            return a
        return max(a, w * best(i + 1, used | s))

    return best(0, 0)


def formulas(n, limit, stats):
    # Even positions encode negative literals. A partial assignment is
    # represented by any consistent set of literals, a full one by n of them.
    pool = tuple(sum(t << (2*i) for i, t in enumerate(word))
                 for word in product((0, 1, 2), repeat=n))
    full = tuple(t for t in pool if t.bit_count() == n)
    cubes = {r: sum(1 << i for i, y in enumerate(full) if y & r == r) for r in pool}
    good = {e: sum(1 << i for i, y in enumerate(full) if y & e) for e in pool}
    space = (1 << len(full)) - 1

    @lru_cache(None)
    def semantic(models):
        valid = {r for r in pool if cubes[r] & models == cubes[r]}
        return {r for r in valid if all((r ^ (1 << i)) not in valid for i in bits(r))}

    for j in range(limit + 1):
        for rows in combinations(pool, j):
            models = space
            for e in rows:
                models &= good[e]
            terms = semantic(models)
            assert terms == minimal(rows, pool)
            sat = Q(models.bit_count(), len(full))
            k = max([1] + [e.bit_count() for e in rows])
            a = Q(2**k - 1, k * 2**k)
            mass = sum(a**r.bit_count() for r in terms)
            cover = packing(k, rows)
            assert mass * cover <= sat
            matching = all(e.bit_count() == k for e in rows) and all(
                not ((e | opposite(e)) & f) for e, f in combinations(rows, 2)
            )
            assert (mass == sat) == (sat == 0 or matching)
            stats["families"] += 1
            stats["positive"] += sat > 0
            stats["strict"] += mass < sat
            if len(rows) == 2 and k >= 2 and all(e.bit_count() == k for e in rows):
                e, f = rows
                s, b = (e & f).bit_count(), (e & opposite(f)).bit_count()
                assert score(k, e, f) == s*(k-s) + b
                assert mass == s*a + ((k-s)**2 - b)*a*a
                assert sat == 1 - Q(2, 2**k) + (0 if b else Q(2**s, 2**(2*k)))
                assert sat <= (1 + Q(2*score(k, e, f), k*k)) * mass
                stats["pairs"] += 1
    stats["functions"] += semantic.cache_info().currsize


def run():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    stats = Counter()
    nonuniform(stats)
    formulas(3, 4, stats)
    formulas(4, 2, stats)
    print("Row systems and price vectors", stats["prices"])
    print("Subfamily inequalities", stats["payoffs"])
    print("Signed formulas and distinct truth tables", stats["families"], stats["functions"])
    print("Satisfiable, strict inequality", stats["positive"], stats["strict"])
    print("Pairs of full clauses of width at least two", stats["pairs"])


if __name__ == "__main__":
    run()
