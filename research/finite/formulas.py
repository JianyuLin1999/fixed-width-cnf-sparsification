"""Finite checks using only Python 3 standard-library combinatorics."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def bits(n):
    while n:
        i = n & -n
        yield i
        n -= i


def sub(n):
    i = n
    while i:
        yield i
        i = (i - 1) & n


@lru_cache(None)
def trees(u):
    """All parse families of trees whose distinct leaves are exactly u."""
    if u & (u - 1) == 0:
        return (frozenset([u]),)
    out = set()
    for a in sub(u):
        b = u ^ a
        if b < a:
            continue
        for f, g in product(trees(a), trees(b)):
            out.add(f | g)
            out.add(frozenset(x | y for x, y in product(f, g)))
    return tuple(out)


def partitions(n, k=0):
    """All equality patterns on the n occurrences, by order of first use."""
    if not n:
        yield ()
    else:
        for j in range(k + 1):
            for tail in partitions(n - 1, max(j + 1, k)):
                yield (1 << j,) + tail


def minimal(family):
    answer = set()
    for a in sorted(family, key=len):
        if not any(b <= a for b in answer):
            answer.add(a)
    return answer


def covers(f):
    """Inclusion-minimal covers, allowing any nonempty test."""
    state = {frozenset()}
    for e in f:
        state = minimal({c | frozenset([d]) for c in state for d in sub(e)})
    return state


def pop(n):
    return bin(n).count("1")


def check(n):
    u = (1 << n) - 1
    patterns = []
    for p in partitions(n):
        pi = [0] * (1 << n)
        for a in sub(u):
            for j, x in enumerate(p):
                if (a >> j) & 1:
                    pi[a] |= x
        inj = [pop(i) == pop(x) for i, x in enumerate(pi)]
        patterns.append((pi, inj))
    valid = bad = trials = 0
    families = trees(u)
    for f in families:
        gs = covers(f)
        assert f in gs
        for pi, inj in patterns:
            h = {pi[e] for e in f}
            h = {e for e in h if all(a == e or a & e != a for a in h)}
            if not all(any(inj[d] and pi[d] == e for d in f) for e in h):
                # The cover consisting of the parses already fails.
                assert any(not any(inj[d] and pi[d] & e == pi[d] for d in f) for e in h)
                bad += 1
                continue
            valid += 1
            for g in gs:
                image = {pi[t] for t in g if inj[t]}
                assert all(any(t & e == t for t in image) for e in h)
                assert all(
                    sum(pop(t) == j for t in image) <= sum(pop(t) == j for t in g)
                    for j in range(1, n + 1)
                )
                trials += 1
    print(
        "occurrences",
        n,
        "trees",
        len(families),
        "partitions",
        len(patterns),
        "admissible",
        valid,
        "excluded",
        bad,
        "projected covers",
        trials,
    )
    return valid, bad, trials


def incidence(d):
    labels = list(product(range(3), repeat=2 * d))
    L = len(labels)
    inv = {w: i for i, w in enumerate(labels)}
    adj = [set() for _ in range(2 * L)]
    incoming = Counter()
    matching = []
    for s in (0, 1):
        for j, x in enumerate(labels):
            for i in range(d):
                y = list(x)
                a = s * d + i
                y[a] = (y[a] + 1 - 2 * s) % 3
                u, v = s * L + j, (1 - s) * L + inv[tuple(y)]
                assert v not in adj[u]
                adj[u].add(v)
                adj[v].add(u)
                incoming[v] += 1
                if s == i == 0:
                    matching.extend([u, v])
    assert set(matching) == set(range(2 * L)) and len(matching) == 2 * L
    assert all(len(a) == 2 * d for a in adj)
    assert all(incoming[i] == d for i in range(2 * L))
    pairs = set()
    for a in adj:
        for pair in combinations(sorted(a), 2):
            assert pair not in pairs
            pairs.add(pair)
    print(
        "axes",
        2 * d,
        "vertices",
        2 * L,
        "edges",
        2 * L * d,
        "distinct neighbour pairs",
        len(pairs),
    )
    return adj


def tails(adj):
    """Enumerate configurations of whole arrays, averaged with exact probabilities."""
    n = len(adj)
    L = n // 2
    masks = [sum(1 << j for j in a) for a in adj]
    counts = Counter()
    for w in range(1 << n):
        if all(w & masks[j] == 0 for j in range(n) if (w >> j) & 1):
            counts[pop(w)] += 1
    for k, m, p in product(
        [1, 2, 3, 8], [1, 2, 5], [Fraction(1, 9), Fraction(1, 2), Fraction(6, 7)]
    ):
        a = (1 - (1 - p) ** m) ** k
        law = sum(c * a**j * (1 - a) ** (n - j) for j, c in counts.items())
        assert (1 - a) ** L <= law <= (1 - a * a) ** L
    print(
        "array configurations",
        1 << n,
        "independent",
        sum(counts.values()),
        "polynomial",
        [counts[j] for j in range(L + 1)],
        "rational comparisons",
        36,
    )


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    checks = [check(n) for n in range(1, 6)]
    print("totals", *[sum(x) for x in zip(*checks)])
    for d in range(1, 5):
        graph = incidence(d)
        if d == 1:
            tails(graph)
    print("PASS")
