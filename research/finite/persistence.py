"""Independent exact checks for Persistent Remainders and Matroid Exchange."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, prod

counts = Counter()


@cache
def subsets(s):
    return tuple(frozenset(t) for j in range(len(s) + 1)
                 for t in combinations(sorted(s), j))


def minimal(family):
    family = set(family)
    return {r for r in family if not any(t < r for t in family)}


def multiply(x, s):
    return prod((x[i] for i in s), start=Q(1))


def add(x, s):
    return sum(x[i] for i in s)


def factor(x, s):
    pairs = sum(multiply(x, t) for t in combinations(s, 2))
    return (prod(1 + x[i] for i in s) - 1 - add(x, s)) / pairs


def cap(n, t):
    a = t / n
    return ((1 + a) ** n - 1 - t) / (comb(n, 2) * a * a)


def prepare(n, z, p, w):
    W = frozenset(range(n))
    x = [a * b for a, b in zip(z, p)]
    c = [a * b for a, b in zip(w, p)]
    powers = {s: multiply(z, s) for s in subsets(W)}
    monomials = {s: multiply(x, s) for s in subsets(W)}
    survive = {s: prod(1 - p[i] for i in s) for s in subsets(W)}
    law = {s: [(r, multiply(p, r) * survive[s - r]) for r in subsets(s)]
           for s in subsets(W)}
    costs = {s: add(w, s) for s in subsets(W)}
    marks = {s: (-2) ** len(s) - 1 for s in subsets(W)}
    positive = min(z + p + w) > 0
    if positive:
        ratios = [factor(x, W - {i}) for i in range(n)]
        best = max(ratios)
        centres = [i for i in W if ratios[i] == best]
        assert centres == [i for i in W if n == 3 or x[i] == min(x)]
        stars = [{frozenset((i, v)) for v in W - {i}} for i in centres]

    def check(H):
        assert all(e and e <= W for e in H)
        rank = max(map(len, H), default=0)
        k = max(1, rank - 1)
        d = max(p)
        alpha = (1 - (1 - d) ** k) / (k * d)
        linear = all(len(e & f) <= 1 for e, f in combinations(H, 2))
        legal = {Y for Y in subsets(W) if not any(e <= Y for e in H)}
        live = {Y: minimal(e - Y for e in H) for Y in legal}
        # Enumerate the two observations directly, identifying equal differences.
        seen = marked = boundary = 0
        for Y in legal:
            for deleted, mass in law[Y]:
                common = live[Y] & live[Y - deleted]
                seen += powers[Y] * mass * sum(monomials[F] * costs[F] for F in common)
                marked += powers[Y] * mass * sum(monomials[F] * marks[F] for F in common)
            boundary += powers[Y] * sum(x[i] * w[i] for i in W - Y if Y | {i} not in legal)
        gap = boundary - seen
        # Recompute from intersections of induced edges, including a signed reward.
        residual = observed = 0
        for Z in subsets(W):
            edges = [e for e in H if e <= Z]
            if not edges:
                continue
            core = frozenset.intersection(*edges)
            escape = sum(r for D, r in law[Z - core] if Z - D in legal)
            residual += powers[Z] * add(c, core) * escape
            observed += powers[Z] * (1 - escape) * sum(marks[D] * r for D, r in law[core])
        assert (gap, marked) == (residual, observed)

        pairs = upper = lower = refined = petals = 0
        exact = True
        for Y in legal:
            blocked = frozenset(i for i in W - Y if Y | {i} not in legal)
            for u in Y:
                A = frozenset(i for i in blocked if Y - {u} | {i} in legal)
                weight = powers[Y] * c[u]
                valid = {R for R in subsets(blocked) if len(R) >= 2 and Y - {u} | R in legal}
                if not valid:
                    continue
                exact &= A in valid
                for R in valid:
                    val = weight * monomials[R]
                    upper += val
                    lower += val * alpha ** len(R)
                    if len(R) == 2:
                        pairs += val
                        refined += val * sum(monomials[T] / comb(len(T) + 2, 2)
                                             for T in subsets(A - R))
                    if linear:
                        rows = [next(e - {u} for e in H if {u, v} <= e) for v in R]
                        petals += weight * powers[R] * prod((1 - survive[e]) / len(e)
                                                            for e in rows)
        assert alpha ** 2 * pairs <= lower <= gap <= upper <= refined
        assert (pairs == 0) == (gap == 0)
        assert gap <= cap(n - 1, sum(x)) * pairs
        if rank <= 2:
            assert gap == upper
        if linear:
            assert gap == petals
            counts["linear"] += 1
            if len(set(map(len, H))) == 1 and len(set(p)) == 1:
                assert gap == lower
        if positive:
            assert (refined == upper) == exact, (H, refined, upper, exact)
            matroid = all(any(I | {i} in legal for i in J - I)
                           for I in legal for J in legal if len(I) < len(J))
            assert (pairs == 0) == matroid
            counts["matroids"] += matroid
            if all(len(e) == 2 for e in H):
                for u in W:
                    N = [v for v in W - {u} if {u, v} in H]
                    if len({frozenset(t) in H for t in combinations(N, 2)}) == 2:
                        assert gap < refined
                        break
                else:
                    assert gap == refined
                counts["neighbourhood"] += 1
            if pairs:
                assert gap <= best * pairs
                assert (gap == best * pairs) == (minimal(H) in stars)
                if n > 3:
                    assert gap < cap(n - 1, sum(x)) * pairs
                counts["positive ratios"] += 1
                counts["maximizers"] += (gap == best * pairs)
        counts["checks"] += 1
        return gap, pairs

    return check

def antichains(n):
    rows = subsets(frozenset(range(n)))[1:]
    for size in range(comb(n, n // 2) + 1):
        for family in combinations(rows, size):
            if all(not a < b for a, b in combinations(family, 2)):
                yield set(family)


def examples(n):
    W = frozenset(range(n))
    if n < 5:
        tables = list(antichains(n))
        assert len(tables) == {3: 19, 4: 167}[n]
    else:
        rows = frozenset(frozenset(t) for t in combinations(W, 2))
        tables = list(subsets(rows))
        assert len(tables) == 1024
    one = [Q(1)] * n
    p = [Q(i + 1, n) for i in range(n)]
    w = [Q(2 * n - i, 3) for i in range(n)]
    for z, prob, costs in [
        (one, [Q(2, 5)] * n, one),
        (w, p, w),
        ([Q(1, i + 1) if i < 2 else Q(1) for i in range(n)], p, one),
        ([Q(0)] + one[1:], p[:-1] + [Q(0)], [Q(1), Q(0)] + w[2:]),
    ]:
        evaluate = prepare(n, z, prob, costs)
        for H in tables:
            evaluate(H)
        for i in W:
            star = {frozenset((i, v)) for v in W - {i}}
            full = {e for e in subsets(W) if len(e) >= 2 and i in e}
            assert evaluate(star) == evaluate(full)
            counts["redundant stars"] += 1
    print(f"n={n}: {len(tables)} families, 4 parameter choices")


def extremal_pairs():
    d = Q(3, 7)
    for k in (1, 2, 3):
        n = 2 * k + 1
        H = {frozenset(range(k + 1)), frozenset(range(k, n))}
        evaluate = prepare(n, [Q(2, n) / d] * n, [d] * n, [Q(1)] * n)
        gap, pairs = evaluate(H)
        assert gap / pairs == ((1 - (1 - d) ** k) / (k * d)) ** 2
        print(f"two edges of size {k + 1}, d={d}, t=2: ratio={gap / pairs}")


if __name__ == "__main__":
    for size in (3, 4, 5):
        examples(size)
    extremal_pairs()
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
