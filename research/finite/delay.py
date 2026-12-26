"""Exact checks of shared vertices, local availability and time composition.

A bitmask represents a vertex set. All 167 antichains on four vertices with no
empty edge are included, including the empty family. The time tests use the
explicit times d log(2), far below the general sufficient threshold. Those
checks are about the listed systems only. They do not verify a universal
constant. All equalities and inequalities use integers or fractions.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from erasure import below, legal, subsets
from queries import antichains
from restriction import bits, integral

GROUND = 15
POWER = 96


def copies(edges, a, count):
    """Keep B shared. Index the two copies of A by bits i and i+4."""
    b = GROUND ^ a
    book = GROUND | (a << 4)
    lifted = tuple(sorted(set(edges) | {(e & b) | ((e & a) << 4) for e in edges}))

    # Count the legal outcomes separately for each fixed shared input.
    ways = {y: sum(legal(edges, x | y) for x in subsets(a)) for y in subsets(b)}
    joined = Counter(x & b for x in subsets(book) if legal(lifted, x))
    for y, number in ways.items():
        assert joined[y] == number**2
        count["sections"] += 1

    # Nonidentical inclusion probabilities: p_A=1/2 and p_B=1/3.
    scale = (1 << (2 * a.bit_count())) * 3**b.bit_count()
    for threshold in sorted(set(ways.values())):
        gate = {y for y, number in ways.items() if number >= threshold}
        assert all(z in gate for y in gate for z in subsets(y))
        mass = sum(1 << (b & ~x).bit_count() for x in subsets(book)
                   if (x & b) in gate and legal(lifted, x))
        expected = sum(Q(2**(b ^ y).bit_count(), 3**b.bit_count()) *
                       Q(ways[y], 1 << a.bit_count())**2 for y in gate)
        assert Q(mass, scale) == expected
        count["gates"] += 1

    # q_A=1/2 and q_B=1/4. An A-dependent purchase gets a factor 1/2.
    weights = [Q(1, 2) if a & (1 << i) else Q(1, 4) for i in range(4)]
    base = integral(weights)(edges)

    @lru_cache(None)
    def optimum(family):
        if not family:
            return Q(0)
        first = family[0]
        choices = []
        for test in subsets(first):
            if not test:
                continue
            original = (test & GROUND) | (test >> 4)
            assert test.bit_count() == original.bit_count()
            fee = prod(weights[i] for i in bits(original))
            if original & a:
                fee /= 2
            residual = tuple(e for e in family if not below(test, e))
            choices.append(fee + optimum(residual))
        return min(choices)

    assert base == optimum(lifted)
    count["prices"] += 1


def law(k, multiple=1):
    """Unnormalized product masses with absence 2^(-multiple*k_i)."""
    odds = [(1 << (multiple * x)) - 1 for x in k]
    p = {x: prod(odds[i] for i in bits(x)) for x in subsets(GROUND)}
    assert sum(p.values()) == 1 << (multiple * sum(k))
    return p


def availability(edges, k, d, count):
    w = tuple(Q(x, d) for x in k)
    tau = integral(w)(edges)
    p = law(k)
    z = sum(p.values())
    # Scores are deliberately computed in the original graph. No link
    # simplification is needed, even when the prefix is already illegal.
    scores = {x: sum(m for y, m in p.items() if legal(edges, x | y)) ** POWER
              for x in p}
    for x, score in scores.items():
        assert (score > 0) == legal(edges, x)
        drift = sum(price * (score - scores[x | (1 << i)])
                    for i, price in enumerate(w))
        assert tau * score <= drift
        count["legal"] += score > 0
        count["prefixes"] += 1

    # One common initial sample and POWER independent continuations.
    expected = sum(p[x] * scores[x] for x in p)
    end = law(k, POWER + 1)
    assert sum(end[x] for x in end if legal(edges, x)) <= expected
    # exp(-d*log(2)*tau) can be irrational. Raise both sides to a common
    # positive integer power before comparing the two integer numerators.
    exponent = d * tau
    assert (expected**exponent.denominator << exponent.numerator) <= (
        z * scores[0]) ** exponent.denominator
    count["shifts"] += 1


def scalar_checks():
    x = Q(7, 10)
    assert x**7 <= Q(1, 12)
    assert prod(1 + x**j for j in (1, 2, 4, 8)) >= Q(13, 4)
    assert POWER == 8 * 12
    for k in range(1, 33):
        eta = Q(1, 2**k)
        assert eta**4 * 16**k == 1
        assert eta**7 * 128**k == 1
        assert 4**k * 128**k == 1 / eta**9
        assert (1 - 3 * eta / 5) * (1 - Q(3, 8)**k) >= 1 - 2 * eta
    assert 4 * Q(1, 16) == Q(1, 4)
    assert POWER * Q(2, 3) == 64


def main():
    count = Counter()
    cases = (((1, 1, 1, 1), 1), ((1, 1, 1, 1), 2),
             ((1, 2, 3, 4), 2), ((0, 2, 2, 3), 2))
    for edges in antichains(GROUND):
        for a in subsets(GROUND):
            copies(edges, a, count)
        for k, d in cases:
            availability(edges, k, d, count)
        count["systems"] += 1
    assert count["systems"] == 167
    scalar_checks()
    print("Shared copies:", count["systems"], "systems,", count["prices"],
          "exact optimum comparisons,", count["sections"], "sections,", count["gates"], "gates")
    print("Pointwise drift:", count["prefixes"], "prefixes,", count["legal"], "legal")
    print("Time shift:", count["shifts"], "integer comparisons, exponent", POWER)
    print("Dyadic prices and recursive penalties: first 32 levels")


if __name__ == "__main__":
    main()
