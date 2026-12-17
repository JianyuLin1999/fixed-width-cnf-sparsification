"""Independent finite checks of branching and the charge decoder, using bit masks."""

from collections import Counter
from functools import lru_cache


def bits(u):
    while u:
        v = u & -u
        yield v
        u ^= v


def subsets(u):
    v = u
    while True:
        yield v
        if not v:
            return
        v = (v - 1) & u


def size(v):
    return bin(v).count("1")


def antichains(u):
    def walk(t, remaining):
        yield t
        while remaining:
            a, *remaining = remaining
            yield from walk(t + (a,), [b for b in remaining if a & b != a])

    yield from walk((), list(range(1, u + 1)))


def legal(u, H):
    return frozenset(x for x in subsets(u) if all(e & x != e for e in H))


def boundary(u, L, x):
    return sum(v for v in bits(u) if (v | x) not in L)


@lru_cache(None)
def question(u, L, num, den):
    for x in sorted(L):
        N = boundary(u, L, x)
        if den * size(N) > num * size(x):
            return x, N
    return None


def trace(u, L, num, den, I):
    f = 0
    chain = []
    while True:
        assert I in L
        Q = question(u, L, num, den)
        if Q is None:
            return f, f | u, tuple(chain)
        x, N = Q
        yes = x & I == x
        chain.append((x, N, yes))
        if yes:
            assert not N & I
            f |= x
            I ^= x
            u &= ~(x | N)
            L = frozenset(y for y in subsets(u) if y | x in L)
        else:
            L = frozenset(y for y in L if x & y != x)


def routes():
    u = 31
    c = Counter()
    for H in antichains(u):
        c["families"] += 1
        L = legal(u, H)
        for a, b in ((0, 1), (1, 3), (1, 2), (1, 1), (3, 2), (2, 1), (3, 1), (5, 1)):
            seen = {}
            for I in L:
                f, C, path = trace(u, L, a, b, I)
                c["traces"] += 1
                c["repeated"] += int(f in seen)
                c["longest"] = max(c["longest"], len(path))
                assert f & I == f and I & C == I
                assert a * size(f) <= b * size(u ^ C)
                assert seen.setdefault(f, (C, path)) == (C, path)
                # Re-run the decision process with only the final unordered set.
                assert trace(u, L, a, b, f) == (f, C, path)
    assert c["families"] == 7580
    print("queries", sorted(c.items()))


def codes():
    u = 15
    samples = [(h, legal(u, h)) for h in antichains(u)]
    c = Counter()
    for H, LH in samples:
        k = max(map(size, H), default=0)
        if k < 2:
            continue
        for _, LK in samples:
            if not LK <= LH:
                continue
            for s in range((k + 1) // 2, k):
                seen = {}
                for X in LK:
                    tails = {e & ~X for e in H}
                    minimal = [
                        f
                        for f in tails
                        if not any(a != f and a & f == a for a in tails)
                    ]
                    covered = []
                    for F in minimal:
                        legal_parts = [b for b in subsets(F) if X | b in LK]
                        if any(X | t not in LK and size(t) <= s for t in subsets(F)):
                            covered.append(
                                next(
                                    t
                                    for t in subsets(F)
                                    if X | t not in LK and size(t) <= s
                                )
                            )
                            continue
                        covered.append(F)
                        c["charges"] += 1
                        for B in legal_parts:
                            if any(B != b and B & b == B for b in legal_parts):
                                continue
                            Y, T = X | B, F ^ B
                            assert size(B) >= s and 1 <= size(T) <= k - s
                            assert boundary(u, LK, Y) & T == T
                            possible = [e for e in H if e & (Y | T) == e]
                            assert possible and all(e & F == F for e in possible)
                            assert Y & ~F == X
                            assert seen.setdefault((Y, T, F), (X, F)) == (X, F)
                            c["codes"] += 1
                            c["multiple_labels"] += int(size(T) > 1)
                    assert all(any(t & e == t for t in covered) for e in H)
    assert len(samples) == 167 and c["multiple_labels"]
    print("codes", sorted(c.items()))


if __name__ == "__main__":
    codes()
    routes()
