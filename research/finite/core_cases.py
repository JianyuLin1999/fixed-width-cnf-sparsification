"""Exact arithmetic on every nonempty downset on five vertices.

The links test is finite evidence for a sufficient condition only.
The continuous optimization over the sampling time is proved separately.
Run with Python 3.10 or later and with assertions enabled.
"""

from fractions import Fraction
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without -O or -OO")

N = 5
ALL = (1 << N) - 1
V = tuple(1 << i for i in range(N))
SETS = tuple(range(ALL + 1))
A, B = 9, 8
Q = Fraction(1, 10)


def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x


def has(down, x):
    return (down >> x) & 1


def families(x, down):
    if x > ALL:
        yield down
        return
    yield from families(x + 1, down)
    if all(has(down, x ^ v) for v in V if v & x):
        yield from families(x + 1, down | (1 << x))


@lru_cache(None)
def minimum(terms):
    if not terms:
        return Fraction(0)
    assert 0 not in terms
    # Cover the first still-uncovered edge. Reuse the chosen test for free.
    return min(
        Q ** test.bit_count()
        + minimum(tuple(e for e in terms if e & test != test))
        for test in subsets(terms[0])
    )


def mass(x, h):
    # e^(p/8) = 9/8, elapsed time = h*p/8.
    return (A**h - B**h) ** x.bit_count() * B ** (h * (N - x.bit_count()))


downsets = sorted(families(1, 1))
assert len(downsets) == len(set(downsets)) == 7580
members = {d: tuple(x for x in SETS if has(d, x)) for d in downsets}
missing = {d: {v for v in V if not has(d, v)} for d in downsets}
low = {d: sum(mass(x, 1) for x in members[d]) for d in downsets}
next_down = {
    d: tuple(
        d ^ (1 << x)
        for x in members[d]
        if x and all(not has(d, x | v) for v in V if not x & v)
    )
    for d in downsets
}


def run(h):
    weight = {x: mass(x, h) for x in SETS}
    high = {d: sum(weight[x] for x in members[d]) for d in downsets}
    # Common positive factors independent of d cancel.
    score = {
        d: Fraction(high[d], low[d] ** 2) * Fraction(A, B) ** len(missing[d])
        for d in downsets
    }
    # Any proper inner downset can be reached by removing maximal elements.
    best = {}
    for d in downsets:
        best[d] = max([score[d]] + [best[e] for e in next_down[d]])
    selected = checks = families_checked = larger = 0
    cheapest = None
    for d in downsets:
        if best[d] != score[d]:
            continue
        selected += 1
        size = high[d]
        maximal_loss = 0
        for x in members[d]:
            added = {v for v in V if not has(d, x | v)} - missing[d]
            aa = sum(weight[y] for y in members[d] if has(d, x | y))
            ll = sum(mass(y, 1) for y in members[d] if has(d, x | y))
            gain = Fraction(A, B) ** len(added)
            assert gain <= 8 ** x.bit_count()
            assert Fraction(aa, size) * 64 ** x.bit_count() >= gain
            assert Fraction(aa, size) * gain <= Fraction(ll, low[d]) ** 2
            maximal_loss += len(added) * weight[x]
            checks += 1
        forbidden = tuple(
            x for x in SETS
            if not has(d, x) and all(has(d, x ^ v) for v in V if x & v)
        )
        total = Fraction(0)
        for v in V:
            prob = Fraction(sum(weight[x] for x in members[d] if not has(d, x | v)), size)
            total += prob
            link = tuple(x ^ v for x in forbidden if x & v)
            if prob < Fraction(1, 2):
                assert 0 not in link
                cost = minimum(link)
                assert cost <= 2 * prob
                if cost > 0:
                    quotient = prob / cost
                    cheapest = quotient if cheapest is None else min(cheapest, quotient)
                    if max(x.bit_count() for x in link) >= 2:
                        larger += 1
            families_checked += 1
        assert total == len(missing[d]) + Fraction(maximal_loss, size)
    print(f"h={h} optima={selected} insertions={checks} links={families_checked}"
          f" higher_rank_uncapped={larger} min_positive_ratio={cheapest}")


if __name__ == "__main__":
    print(f"downsets={len(downsets)} vertices={N} q={Q} exp(p/8)={A}/{B}")
    for time in range(5, 9):
        run(time)
    print("PASS (finite cases only)")
