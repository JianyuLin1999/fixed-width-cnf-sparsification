"""Independent exact checks for count patterns. Standard library only."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask


def minimal(sets):
    return [s for s in sets if not any(t != s and s & t == t for t in sets)]


def core():
    # Test the change of variables independently of any derivative.
    # Odds are deliberately unequal and need not be exponentials here.
    W = 15
    odds = [2, 3, 5, 7]
    weights = [11, 13, 17, 19]
    val = lambda x: prod(odds[i] for i in range(4) if x >> i & 1)
    price = lambda x: prod(weights[i] for i in range(4) if x >> i & 1)
    v = [val(x) for x in range(16)]
    w = [price(x) for x in range(16)]
    n = 0
    for u in range(1 << W):
        H = [i + 1 for i in range(W) if u >> i & 1]
        a = b = c = d = 0
        for X in range(16):
            present = [e for e in H if e & X == e]
            if not present:
                F = minimal(set(e & ~X for e in H))
                a += v[X] * sum(w[f] for f in F)
                c += v[X] * sum(w[f] for f in F if bin(f).count("1") == 1)
                n += len(F)
            else:
                K = X
                for e in present:
                    K &= e
                b += sum(v[X ^ f] * w[f] for f in subsets(K) if f)
                d += sum(v[X ^ f] * w[f] for f in subsets(K) if bin(f).count("1") == 1)
        assert (a, c) == (b, d)
    print("Core exchange: 32768 families,", n, "sample / minimal difference pairs.")


def levels():
    # p=1 (time), L=1, q=1/(1024*d); 1-exp(-1)>3/5.
    # x is the total label rate. We check the strongest suffix for each
    # possible lowest label. 1-x <= exp(-x). Larger x uses rational
    # binomial bounds (1-u/m)^m <= exp(-u) <= exp(-x) when x<=u.
    m = large = 0
    for d in (1, 2, 4, 8):
        a = 1024 * d
        for n in range(1, 161):
            h = 64 * n // a + 1
            assert 1 <= h <= n
            if h > 1:
                large += 1
            denom = 5**n
            num = denom
            tail = 0
            for j in range(n, h - 1, -1):
                num -= comb(n, j) * 3**j * 2 ** (n - j)
                tail += comb(n, j) * a ** (n - j) if j != h else n * a ** (n - 1)
                x = Q(tail, 2 * a ** (n - 1))
                if x <= Q(1, 2):
                    low = 1 - x
                else:
                    assert x <= Q(17 * n, 32)
                    low = Q(303, 320) ** (10 * n)
                assert Q(num, denom) <= low, (d, n, j)
                m += 1
    print("Joint misses:", m, "suffixes,", large, "instances with cut above one.")


def partitions(n, limit):
    if n == 0:
        yield ()
    for s in range(1, min(limit, n) + 1):
        for rest in partitions(n - s, s):
            yield (s,) + rest


def antichains(U):
    yield ()
    for i, v in enumerate(U):
        others = [w for w in U[i + 1 :] if not all(a <= b for a, b in zip(v, w))]
        for more in antichains(others):
            yield (v,) + more


def lift():
    # Test every possible integer cut, independent of the analytic hypothesis.
    # Each outer test lifts correctly iff every original edge to which it
    # applies contains at least one lifted test. This checks every cover at once.
    U = list(range(32))
    q = Q(1, 17)
    num = cnt = valid = cost = 0
    for sizes in partitions(5, 5):
        pools = [((1 << n) - 1) << sum(sizes[:i]) for i, n in enumerate(sizes)]
        counts = [tuple(bin((x & b)).count("1") for b in pools) for x in U]
        V = sorted(set(counts) - {counts[0]}, key=sum)
        contains = {
            a: sum(
                1 << x
                for x, c in enumerate(counts)
                if all(u <= v for u, v in zip(a, c))
            )
            for a in V
        }
        allA = list(antichains(V))
        num += len(allA)
        for cuts in product(*(range(1, n + 1) for n in sizes)):

            def f(a):
                return tuple((i, max(cuts[i], j)) for i, j in enumerate(a) if j)

            prices = {
                (i, j): (n * q if j == h else comb(n, j) * q**j)
                for i, (n, h) in enumerate(zip(sizes, cuts))
                for j in range(h, n + 1)
            }
            emitted = {
                l: sum(1 << x for x, c in enumerate(counts) if c[l[0]] >= l[1])
                for l in prices
            }
            tests = {
                (i, j): [
                    s
                    for s in subsets(pools[i])
                    if bin(s).count("1") == (1 if j == cuts[i] else j)
                ]
                for i, j in prices
            }
            bad = {}
            for a in V:
                F = f(a)
                seen = (1 << 32) - 1
                for l in F:
                    seen &= emitted[l]
                bad[a] = seen
                assert seen & ~contains[a] == 0
                for k in range(1, len(F) + 1):
                    for D in combinations(F, k):
                        liftset = {sum(t) for t in product(*(tests[l] for l in D))}
                        assert 0 not in liftset
                        assert sum(q ** bin(s).count("1") for s in liftset) == prod(
                            prices[l] for l in D
                        )
                        for x, c in enumerate(counts):
                            if c == a:
                                assert any(x & s == s for s in liftset)
                                cost += 1
            for A in allA:
                b = t = 0
                for a in A:
                    b |= bad[a]
                    t |= contains[a]
                assert b & ~t == 0
                cnt += 1
                valid += 32
    print("Five-vertex integer partitions: 7, antichains summed over partitions:", num)
    print(
        "Antichain / cut pairs:",
        cnt,
        "sample checks:",
        valid,
        "edge / test lifts:",
        cost,
    )


if __name__ == "__main__":
    core()
    levels()
    lift()
