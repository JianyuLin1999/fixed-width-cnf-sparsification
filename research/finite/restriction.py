"""Independent finite audit of formula (4), without a solver or floating point."""

import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


def bits(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a -= b


def tests(e):
    # Every nonempty submask.
    f = e
    while f:
        yield f
        f = (f - 1) & e


def integral(weights):
    @lru_cache(None)
    def cost(f):
        return prod((weights[i] for i in bits(f)), start=F(1))

    @lru_cache(None)
    def optimum(edges):
        if not edges:
            return F(0)
        # Every integral solution must hit the first edge by at least one test.
        return min(
            cost(f) + optimum(tuple(e for e in edges if f & e != f))
            for f in tests(edges[0])
        )

    return optimum


def lift(e):
    for choices in product((0, 1), repeat=len(list(bits(e)))):
        yield sum(1 << (2 * v + b) for v, b in zip(bits(e), choices))


def check(y):
    large = integral((y,) * 6)
    base = {z: integral(tuple(y * n for n in z)) for z in product(range(3), repeat=3)}
    n = 0
    for code in range(128):
        H = tuple(i + 1 for i in bits(code))
        G = tuple(sorted(d for e in H for d in lift(e)))
        assert len(set(G)) == len(G)
        for survivors in range(64):
            z = tuple(len(list(bits((survivors >> (2 * v)) & 3))) for v in range(3))
            J = tuple(d for d in G if d & survivors == d)
            big, small = large(J), base[z](H)
            assert big == small, (y, H, survivors, J, z, big, small)
            n += 1
    return n


def two_rows(y):
    opt = integral((y,) * 4)
    edges = tuple(lift(3))
    return sum(opt(tuple(e for e in edges if e & s == e)) for s in range(16)) / 16


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Enable assertions.")
    print("All labelled hypergraphs with nonempty edges on three base points")
    print("Two clones per point, all 64 restrictions, rational prices")
    total = 0
    for y in (F(1, 3), F(1, 2), F(3, 4), F(1), F(8, 5)):
        n = check(y)
        assert n == 128 * 64
        total += n
        print("price", y, "equalities", n)
    for y, v in ((F(1, 2), F(1, 4)), (F(1), F(5, 8)), (F(8, 5), F(1))):
        assert two_rows(y) == v
        print("two rows of two, price", y, "mean optimum", v)
    print("PASS", total, "equalities and three exact means")
