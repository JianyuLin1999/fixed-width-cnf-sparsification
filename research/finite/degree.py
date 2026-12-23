"""Exact small instances of the two ways to pay for a fingerprint.

Use q=1/4, delta=1/b. A vertex costs 3mb and a lost long edge costs
4b/4^m. The short problem uses the interval procedure at odds 2 or 4.
All comparisons, including the fractional matching test, use integers.
"""

from collections import Counter
from functools import lru_cache
from itertools import product

from intervals import price, query
from queries import antichains, bits, legal, size, subsets


def included(edges, U):
    return tuple(e for e in edges if e & U == e)


def traces(H, S, B):
    return tuple(sorted({e & ~S for e in included(H, S | B)}))


@lru_cache(None)
def choose(H, m, b, S, C):
    """Return a failed restriction with short tests or an excess of long edges."""
    for B in sorted(subsets(C ^ S), key=lambda x: (size(x), x)):
        T = traces(H, S, B)
        if 4 * b * price(T) <= 4**5 * size(B):
            continue
        A = tuple(e for e in T if size(e) <= m)
        if 16 * b * price(A) > 3 * 4**5 * size(B):
            return "short", B
        L = tuple(e for e in included(H, S | B) if size(e & ~S) > m)
        assert 4 * b * len(L) > 4**m * size(B)
        return "long", B
    return None


@lru_cache(None)
def short_stage(A, U, i, m, b):
    L = legal(U, A)
    S, C = 0, U
    while True:
        v = query(L, 2 * m, 4 * b, S, C)[2]
        if not v:
            break
        if i & v:
            S |= v
        else:
            C ^= v
    assert C != U
    assert size(S) <= 3 * m * b * size(U ^ C)
    for B in subsets(C ^ S):
        assert 16 * b * price(traces(A, S, B)) <= 3 * 4**5 * size(B)
    return S, C


def route(U, problems, I, K, weights):
    S, C, path = 0, U, []
    while True:
        for j, (H, m, b) in enumerate(problems):
            fail = choose(H, m, b, S, C)
            if fail:
                break
        else:
            return S, C, tuple(path)
        kind, B = fail
        old, top = S, C
        if kind == "short":
            A = tuple(e for e in traces(H, S, C ^ S) if size(e) <= m)
            T, L = short_stage(A, C ^ S, I ^ S, m, b)
            C, S = S | L, S | T
        else:
            S |= I & B
            C &= I | ~B
            assert not included(included(H, old | B), C)
        assert C != top and C & top == C
        assert old & S == old and S & I == S and I & C == I
        paid = sum(w for e, w in weights.items() if top & e == e and C & e != e)
        assert size(S ^ old) <= K * size(top ^ C) + paid
        if kind == "long":
            assert size(B) < paid
        path.append((j, kind, S, C))


def check(U, problems, stats):
    stats["instances"] += 1
    L = legal(U, tuple(e for H, _, _ in problems for e in H))
    K = max(3 * m * b for _, m, b in problems)
    weights = {}
    for H, m, b in problems:
        for e in H:
            if size(e) > m:
                weights[e] = max(weights.get(e, 0), 4 * b // 4**m)
    outcomes = {I: route(U, problems, I, K, weights) for I in L}
    stats["inputs"] += len(outcomes)
    for I, (S, C, path) in outcomes.items():
        assert outcomes[S] == (S, C, path)
        if S != I:
            continue
        stats["cells"] += 1
        stats["both kinds"] += len({z[1] for z in path}) == 2
        stats["constraints combined"] += len({z[0] for z in path}) > 1
        stats["positive long answers"] += any(
            z[1] == "long" and z[2] != (path[i - 1][2] if i else 0)
            for i, z in enumerate(path)
        )
        for J in L:
            assert (outcomes[J][0] == S) == (J & S == S and J & C == J)
        lost = sum(w for e, w in weights.items() if C & e != e)
        assert size(S) <= K * size(U ^ C) + lost
        for H, _, b in problems:
            for B in subsets(C ^ S):
                assert 4 * b * price(traces(H, S, B)) <= 4**5 * size(B)
                stats["terminal costs"] += 1


def packing(U, H):
    # Finner at probability 1/2 with two systems of matching weights.
    for weights in ({e: 1 for e in H}, {e: 2 ** (5 - size(e)) for e in H}):
        D = max(sum(w for e, w in weights.items() if e & v) for v in bits(U))
        lhs, rhs = len(legal(U, H)) ** D, 2 ** (size(U) * D)
        for e, w in weights.items():
            lhs *= 2 ** (w * size(e))
            rhs *= (2 ** size(e) - 1) ** w
        assert lhs <= rhs


def main():
    single, double = Counter(), Counter()
    for H in antichains(31):
        packing(31, H)
        for m, b in ((1, 8), (2, 16)):
            check(31, [(H, m, b)], single)
    pairs = tuple(antichains(15))
    for H, G in product(pairs, repeat=2):
        check(15, [(H, 1, 8), (G, 2, 16)], double)
    assert single["instances"] == 2 * 7580 and double["instances"] == 167**2
    assert single["both kinds"] and single["positive long answers"]
    assert double["constraints combined"] and double["both kinds"]
    print("weighted packing inequalities", 2 * 7580)
    for name, stats in (("five vertices", single), ("ordered pairs on four vertices", double)):
        print(name)
        for key, value in sorted(stats.items()):
            print(f"  {key} = {value}")


if __name__ == "__main__":
    main()
