"""Direct enumeration vs packet marking, local equations and actual DIMACS output."""

import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

import folded as implementation


def oracle(b):
    p, k, n = b.p, b.k, b.n

    def label(v, j):
        return tuple((v[s] - v[0] * (j**s)) % p for s in range(1, k + 1))

    points = [tuple(reversed(x)) for x in product(range(n), repeat=k + 1)]
    index = defaultdict(set)
    for a, v in enumerate(points, 1):
        assert b.point(a) == v and b.number(v) == a
        for j in range(b.count):
            index[(j, label(v, j))].add(a)
    words, good = Counter(), set(combinations(range(1, len(points) + 1), 2))
    for c in product(range(p), repeat=b.d):
        hits = set()
        for i in range(b.length):
            row = [(b.gamma ** (k * i + r)) % p for r in range(k)]
            z = [row[0]] + [
                sum(coeff * x**a for a, coeff in enumerate(c)) % p for x in row
            ]
            for j in range(b.count):
                hits.update(index.get((j, label(z, j)), ()))
        words[frozenset(hits)] += 1
        good.difference_update(combinations(sorted(hits), 2))
    return words, good


def file_test(name, b, edges):
    tool = Path(__file__).parent / "folded.py"
    cmd = [sys.executable, "-B", str(tool), "--demo", name, "--copies", "3"]
    got = subprocess.run(cmd, check=True, capture_output=True, text=True)
    rows = got.stdout.splitlines()
    assert rows[0].split() == ["p", "cnf", str(3 * b.size), str(3 * len(edges))]
    seen = []
    for row in rows[1:]:
        x, y, z = map(int, row.split())
        assert x < y and z == 0
        seen.append((x, y))
    assert seen == [
        (i * b.size + a, i * b.size + b0) for i in range(3) for a, b0 in sorted(edges)
    ]
    assert "demonstration" in got.stderr


def main():
    for name, b in implementation.DEMOS.items():
        words, good = oracle(b)
        assert not implementation.threshold(b, 100, Fraction(1, 4))
        assert Counter(map(frozenset, b.letters())) == words
        assert list(b.edges()) == sorted(good)
        for x, y in product(range(1, b.size + 1), repeat=2):
            assert b.edge(x, y) == ((min(x, y), max(x, y)) in good)
        file_test(name, b, good)
        print(
            f"{name:8} h={b.size} messages={sum(words.values())} "
            f"pairs={b.size * (b.size - 1) // 2} retained={len(good)} output={3 * len(good)}"
        )
    try:
        implementation.recipe(2, 20, 70)
    except ValueError as exc:
        assert "too small" in str(exc)
    else:
        raise AssertionError("Small invalid parameters accepted")
    for p in (2, 3):
        pairs = tuple(product(range(p), repeat=2))
        for rows in product(product(range(p), repeat=3), repeat=3):
            expected = any(
                all((a * x + b * y - c) % p == 0 for a, b, c in rows) for x, y in pairs
            )
            assert implementation.consistent(rows, p) == expected
    print(
        "PASS. Toy parameters only. All checks compare finite descriptions, not the asymptotic guarantee."
    )


if __name__ == "__main__":
    main()
