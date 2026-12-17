#!/usr/bin/env python3
"""Exact small set checks for Sections 2 and 3. No Lean library is used."""

from collections import Counter
from itertools import combinations


def test(n, clutters_only):
    pool = range(1 << n)
    letters = [1 << i for i in range(n)]
    size = [bin(c).count("1") for c in pool]

    def sub(i, j):
        return not (i & ~j)

    subsets = [[i for i in pool if sub(i, j)] for j in pool]

    def systems(H=(), rest=tuple(pool[1:])):
        yield H
        for j, x in enumerate(rest):
            nxt = rest[j + 1 :]
            if clutters_only:
                nxt = tuple(y for y in nxt if not sub(x, y))
            yield from systems(H + (x,), nxt)

    nf = nx = nm = failed = ne = 0
    dist = Counter()

    def marks(H):
        out = set()
        for E in H:
            traces = set(E & F for F in H if size[E & F] >= 2)
            for A, B in combinations(traces, 2):
                if not sub(A, B) and not sub(B, A):
                    for U in (A, B):
                        out.update(s for s in subsets[U] if size[s] >= 2)
        return out

    for H in systems():
        nf += 1
        M = marks(H)
        # Compute degeneracy directly as the largest minimum degree.
        d = 0
        for E in H:
            for S in subsets[E][1:]:
                d = max(
                    d,
                    min(
                        sum((v | u) in M for u in letters if u & S)
                        for v in letters
                        if v & S
                    ),
                )
        dist[d] += 1
        assert all(size[s] <= d + 1 for s in M)
        for v in letters:
            link = {E & ~v for E in H if E & v}
            assert all((S | v) in M for S in marks(link))
        ok = [not any(sub(e, x) for e in H) for x in pool]
        left, right = set(), set()
        for X in pool:
            if ok[X]:
                nx += 1
                diffs = {e & ~X for e in H}
                active = {
                    s for s in diffs if not any(t != s and sub(t, s) for t in diffs)
                }
                for S in active & M:
                    left.add((X | S, S))
                for E in H:
                    ne += 1
                    if any(not ok[X | v] or ok[X | (E & ~v)] for v in letters if v & E):
                        continue
                    failed += 1
                    assert any(sub(s, E) for s in active & M)
            else:
                core = X
                for E in H:
                    if sub(E, X):
                        core &= E
                for S in M:
                    if sub(S, core):
                        right.add((X, S))
        assert left == right
        nm += len(left)
    print("Vertices", n, "antichains only", clutters_only)
    print(
        "Families",
        nf,
        "legal pairs",
        nx,
        "legal triples",
        ne,
        "failed one-point tests",
        failed,
    )
    print("Marked bijections, number of individual records", nm)
    print("Degeneracy distribution", sorted(dist.items()))
    assert nf == (7580 if clutters_only else 32768)
    assert failed and nm


if __name__ == "__main__":
    test(4, False)
    test(5, True)
