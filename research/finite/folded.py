"""Deterministic blocks for the width-two profile (Appendix B).
Standard library, Python 3.10+. All variable numbers are one-based.
"""

import argparse
import sys
from dataclasses import dataclass
from itertools import combinations, product
from math import isqrt


def prime(p):
    return p >= 2 and all(p % z for z in range(2, isqrt(p) + 1))


def primitive(p, g):
    return 0 < g < p and all(pow(g, i, p) != 1 for i in range(1, p - 1))


def consistent(rows, p):
    """Solve a rectangular augmented matrix modulo a prime, including repeated rows."""
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v) - 1):
            v[j] %= p
            if not v[j]:
                continue
            if j not in basis:
                inv = pow(v[j], -1, p)
                basis[j] = [(a * inv) % p for a in v]
                break
            v = [(a - v[j] * b) % p for a, b in zip(v, basis[j])]
        else:
            if v[-1] % p:
                return False
    return True


@dataclass(frozen=True)
class Block:
    n: int  # grid side N
    p: int  # prime
    k: int  # folding parameter K, unrelated to CNF width
    d: int  # number of coefficients
    length: int  # rows L
    count: int  # number of directions C
    gamma: int

    def __post_init__(self):
        if not (
            1 <= self.n < self.p and prime(self.p) and primitive(self.p, self.gamma)
        ):
            raise ValueError("Require 1 <= N < prime p and a primitive gamma")
        if min(self.k, self.d, self.length, self.count) < 1 or self.count > self.p:
            raise ValueError("Invalid dimensions or direction count")
        if self.k * self.length > self.p - 1:
            raise ValueError("Disjoint windows require K L <= p-1")

    @property
    def size(self):
        return self.n ** (self.k + 1)

    def point(self, number):
        if not 1 <= number <= self.size:
            raise ValueError("Point number outside block")
        x = number - 1
        a = []
        for _ in range(self.k + 1):
            x, r = divmod(x, self.n)
            a.append(r)
        return tuple(a)

    def number(self, v):
        if len(v) != self.k + 1 or any(a < 0 or a >= self.n for a in v):
            return None
        z = 0
        for a in reversed(v):
            z = z * self.n + a
        return z + 1

    def equations(self, v):
        p = self.p
        for i in range(self.length):
            s = pow(self.gamma, self.k * i, p)
            for j in range(self.count):
                rows = []
                for r in range(self.k):
                    x = s * pow(self.gamma, r, p) % p
                    rhs = (v[r + 1] + (s - v[0]) * pow(j, r + 1, p)) % p
                    rows.append([pow(x, a, p) for a in range(self.d)] + [rhs])
                yield rows

    def edge(self, a, b):
        """Lean PacketOutput.local_access, extended to reduced test parameters."""
        x, y = self.point(a), self.point(b)
        if x == y:
            return False
        return not any(
            consistent(left + right, self.p)
            for left in self.equations(x)
            for right in self.equations(y)
        )

    def letters(self):
        """Enumerate all test letters, preserving repeated letters."""
        p, k = self.p, self.k
        axes = [tuple(pow(j, r, p) for r in range(k + 1)) for j in range(self.count)]
        rows = [
            tuple(pow(self.gamma, k * i + r, p) for r in range(k))
            for i in range(self.length)
        ]
        for c in product(range(p), repeat=self.d):

            def evaluate(x):
                value = 0
                for a in reversed(c):
                    value = (value * x + a) % p
                return value

            found = set()
            for row in rows:
                z = (row[0], *(evaluate(x) for x in row))
                for axis in axes:
                    for u in range(p):
                        point = tuple((a + u * t) % p for a, t in zip(z, axis))
                        v = self.number(point)
                        if v is not None:
                            found.add(v)
            yield found

    def edges(self):
        """Mark nonedges and emit separated unordered pairs."""
        h = self.size
        forbidden = [bytearray(h + 1) for _ in range(h + 1)]
        for letter in self.letters():
            for a, b in combinations(letter, 2):
                forbidden[min(a, b)][max(a, b)] = 1
        for a in range(1, h + 1):
            for b in range(a + 1, h + 1):
                if not forbidden[a][b]:
                    yield a, b

    def dimacs(self, copies, out):
        if copies < 1:
            raise ValueError("Need at least one block")
        edges = list(self.edges())
        out.write(f"p cnf {self.size * copies} {len(edges) * copies}\n")
        for m in range(copies):
            for a, b in edges:
                out.write(f"{m * self.size + a} {m * self.size + b} 0\n")


def recipe(n, k, t, p=None, gamma=None):
    """Appendix B. The caller selects N,K,t. No enumeration with reduced constants here."""
    if n < 2 or k < 10 or t < 1:
        raise ValueError("Require N >= 2, K >= 10, t >= 1")
    d = 2 * k - 4
    w = (k + 1) * (2 + k * d)
    b = (2 * w) ** (k + 1)
    j = 1 + 2 * b * k * 2 ** (k + 1) * (2 * t)
    if 2 * n < max(2 * j, w):
        raise ValueError(
            "Every prime up to 2N is too small for these directions and windows"
        )
    if p is None:
        p = next(z for z in range(n + 1, 2 * n + 1) if prime(z))
    if not (n < p <= 2 * n and prime(p)):
        raise ValueError("Need a prime in (N,2N]")
    if gamma is None:
        gamma = next(z for z in range(1, p) if primitive(p, z))
    return Block(n, p, k, d, (p // w) * (2 + k * d), 2 * j, gamma)


def threshold(block, t, delta):
    """Finite sufficient bounds on p from Threshold.ready. Use Fraction for exact delta.
    Pass the block returned by recipe. The rate inequalities for N remain separate.
    """
    n, p, k, c = block.n, block.p, block.k, block.count
    w = (k + 1) * (2 + k * block.d)
    b = (2 * w) ** (k + 1)
    expected = 2 * (1 + 2 * b * k * 2 ** (k + 1) * (2 * t))
    r = 1 + 2 * t * k * c * c
    return (
        n >= 2
        and p <= 2 * n
        and k >= 10
        and t > 0
        and 0 < delta < 1
        and delta * t >= 16
        and delta * (k + 1) >= 22
        and block.d == 2 * k - 4
        and c == expected
        and block.length == (p // w) * (2 + k * block.d)
        and p >= max(4, w, block.d + 2, c, b * c * c, r)
        and p.bit_length() > r
        and 2 * (c * c + 1) * 2 ** (k + 1) <= delta * p
    )


DEMOS = {
    "two": Block(3, 5, 2, 2, 2, 1, 2),
    "several": Block(3, 7, 2, 2, 3, 2, 3),
    "three": Block(2, 7, 3, 2, 2, 2, 3),
    "four": Block(2, 11, 4, 4, 2, 2, 2),
}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    select = parser.add_mutually_exclusive_group(required=True)
    select.add_argument("--demo", choices=sorted(DEMOS), help="Reduced parameters only")
    select.add_argument("--recipe", nargs=3, type=int, metavar=("N", "K", "t"))
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--edge", type=int, nargs=2, metavar=("v", "w"))
    action.add_argument("--copies", type=int, help="Emit the DIMACS formula to stdout")
    args = parser.parse_args()
    if args.demo:
        print("Small demonstration only. No asymptotic guarantee.", file=sys.stderr)
        block = DEMOS[args.demo]
    else:
        block = recipe(*args.recipe)
        print(
            "Check the integer thresholds and rate assumptions in Appendix B.",
            file=sys.stderr,
        )
    if args.edge:
        print(int(block.edge(*args.edge)))
    else:
        block.dimacs(args.copies, sys.stdout)
