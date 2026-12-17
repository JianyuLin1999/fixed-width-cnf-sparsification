"""Independent checks of finite definitions in the universality manuscript.

Run from this directory with Python >=3.9 and assertions enabled.
No files, network access, cached calculations or third-party packages are used.
A host graph is a subset of the M possible edges. A graph property is a bit
vector of length 2**M. Its bit at mask G states whether G has that property.
The program does not verify any limit.
"""

import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
count = getattr(int, "bit_count", lambda x: bin(x).count("1"))


@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))


def pack(n, es):
    idx = {e: i for i, e in enumerate(pairs(n))}
    return sum(1 << idx[tuple(sorted(e))] for e in es)


def unpack(n, bits):
    return [e for i, e in enumerate(pairs(n)) if bits >> i & 1]


def images(n, m, es):
    # All injections, including all choices of omitted vertices.
    return {pack(n, ((p[x], p[y]) for x, y in es)) for p in permutations(range(n), m)}


def degree_ok(n, es, d):
    deg = [0] * n
    for i, j in es:
        deg[i] += 1
        deg[j] += 1
    return max(deg, default=0) <= d


@lru_cache(None)
def maximal_types(m, d):
    # A maximal graph may not have two nonadjacent unsaturated vertices.
    # Every graph of maximum degree <=d extends to one of these on the
    # same vertex set by adding edges. Prune degrees during the search.
    es = pairs(m)
    deg = [0] * m
    seen, result = set(), []

    def visit(i, mask):
        if i == len(es):
            if mask in seen:
                return
            if any(
                deg[x] < d and deg[y] < d and not (mask >> j & 1)
                for j, (x, y) in enumerate(es)
            ):
                return
            graph = unpack(m, mask)
            assert degree_ok(m, graph, d)
            result.append(graph)
            seen.update(images(m, m, graph))
            return
        visit(i + 1, mask)
        x, y = es[i]
        if deg[x] < d and deg[y] < d:
            deg[x] += 1
            deg[y] += 1
            visit(i + 1, mask | (1 << i))
            deg[x] -= 1
            deg[y] -= 1

    visit(0, 0)
    return result


def with_edge(universe, i):
    # Repeated block of zeros followed by ones, both of length 2**i.
    k = 1 << i
    return (universe // ((1 << k) + 1)) << k


def as_bits(size, entries):
    raw = bytearray((size + 7) // 8)
    for x in entries:
        raw[x // 8] |= 1 << (x % 8)
    return int.from_bytes(raw, "little")


def supersets(n, minimal, flags, universe):
    b = as_bits(1 << len(pairs(n)), minimal)
    for i, f in enumerate(flags):
        b |= (b & (universe ^ f)) << (1 << i)
    return b


def uncovered_counts(n, d, flags, universe):
    # Here d denotes the clique size.
    hit = [0] * n
    for vs in combinations(range(n), d):
        b = universe
        for e in combinations(vs, 2):
            b &= flags[pairs(n).index(e)]
        for v in vs:
            hit[v] |= b
    z = [universe]
    for b in hit:
        z = [(t & b) | (u & (universe ^ b)) for t, u in zip(z + [0], [0] + z)]
    assert sum(map(count, z)) == count(universe)
    return z


def edge_layers(flags, universe):
    layers = [universe]
    for b in flags:
        layers = [
            (t & (universe ^ b)) | (u & b) for t, u in zip(layers + [0], [0] + layers)
        ]
    return layers


def first_good(u, enough, flags, universe, layers):
    # Count permutations where the FIRST two passage times coincide.
    # Both properties are increasing, neither inclusion is assumed.
    # At the first crossing of the union, check the intersection.
    either = u | enough
    if either & 1:
        return Fraction(u & enough & 1, 1)
    M = len(flags)
    crossings = 0
    incorrect = 0
    for i, f in enumerate(flags):
        # f forces edge i present. Shift compares to the previous host.
        first = f & either & (universe ^ (either << (1 << i)))
        wrong = first & (universe ^ (u & enough))
        for k, layer in enumerate(layers[1:], 1):
            weight = factorial(k - 1) * factorial(M - k)
            crossings += count(first & layer) * weight
            incorrect += count(wrong & layer) * weight
    assert crossings == factorial(M)
    return Fraction(crossings - incorrect, crossings)


def good_orders(n, bad):
    # Independent DP. Counts all permutations avoiding bad states.
    M = len(pairs(n))
    size = 1 << M
    table = [0] * size
    flags = bad.to_bytes((size + 7) // 8, "little")
    table[0] = int(not (bad & 1))
    for s in range(1, size):
        if flags[s // 8] >> (s % 8) & 1:
            continue
        x = s
        total = 0
        while x:
            b = x & -x
            total += table[s ^ b]
            x ^= b
        table[s] = total
    if n <= 4:
        # Verify the DP by a third calculation using every edge order.
        successes = 0
        for perm in permutations(range(M)):
            x = 0
            if bad & 1:
                continue
            for j in perm:
                x |= 1 << j
                if bad >> x & 1:
                    break
            else:
                successes += 1
        assert table[-1] == successes
    return Fraction(table[-1], factorial(M))


def brute_universal(n, m, d, flags, universe):
    # All target graphs and all injections, with no maximality check
    # and no use of the supersets transform or of the orbit cache.
    check = universe
    for t in range(1 << len(pairs(m))):
        edges = unpack(m, t)
        if not degree_ok(m, edges, d):
            continue
        contains = 0
        for g in permutations(range(n), m):
            test = universe
            for x, y in edges:
                test &= flags[pairs(n).index(tuple(sorted((g[x], g[y]))))]
            contains |= test
        check &= contains
    return check


def audit(n, delta):
    M = len(pairs(n))
    all_hosts = (1 << (1 << M)) - 1
    flags = [with_edge(all_hosts, i) for i in range(M)]
    layers = edge_layers(flags, all_hosts)
    z = uncovered_counts(n, delta + 1, flags, all_hosts)
    errors = 0
    for a in range(min(n - delta, 3)):
        m = n - a
        types = maximal_types(m, delta)
        u = all_hosts
        for graph in types:
            u &= supersets(n, images(n, m, graph), flags, all_hosts)
        if n <= 5:
            assert u == brute_universal(n, m, delta, flags, all_hosts)
        k = a + int(m % (delta + 1) != 0)
        enough = sum(z[: k + 1])
        # Deterministic necessity uses the full remainder. If the
        # uncovered vertices are independent, one can sharpen to k.
        assert not (u & ~sum(z[: a + (m % (delta + 1)) + 1]))
        adjacent = 0
        unseen = [0] * n
        for vs in combinations(range(n), delta + 1):
            clique = all_hosts
            for e in combinations(vs, 2):
                clique &= flags[pairs(n).index(e)]
            for v in vs:
                unseen[v] |= clique
        for i, (x, y) in enumerate(pairs(n)):
            adjacent |= flags[i] & ~(unseen[x] | unseen[y])
        assert not (u & ~enough & ~adjacent)
        if m % (delta + 1) < 2:
            assert not (u & ~enough)
        corrected = count(u & enough & ~sum(z[: a + 1]))
        bad = enough ^ u
        errors |= bad
        prob = first_good(u, enough, flags, all_hosts, layers)
        if n <= 6:
            assert prob == good_orders(n, bad)
        assert 0 <= prob <= 1
        if (n, delta, a) == (4, 2, 0):
            # One triangle plus an isolated point fails to contain C4.
            host = pack(4, [(0, 1), (1, 2), (0, 2)])
            assert (bad >> host) & 1
        if (n, delta, a) == (5, 2, 0):
            assert prob == Fraction(1, 28)
            assert (count(u), count(enough & ~u), count(u & ~enough)) == (206, 200, 60)
            # A 5-cycle with chord 01 forming the sole triangle 014
            # is universal but leaves two adjacent vertices uncovered.
            bad_host = pack(5, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3)])
            assert ((u & z[2]) >> bad_host) & 1
            # K4 minus the edge 12, plus a root 0 joined to 1 and 2.
            host = pack(5, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)])
            assert ((u & z[1]) >> host) & 1
        print(
            n,
            delta,
            a,
            k,
            len(types),
            1 << M,
            count(u),
            count(enough & ~u),
            count(u & ~enough),
            corrected,
            prob,
        )
    print("all", n, delta, min(n - delta - 1, 2), good_orders(n, errors), flush=True)


if __name__ == "__main__":
    assert sys.version_info >= (3, 9)
    print(
        "n delta a cutoff target_types hosts universal false_positives "
        "false_negatives needs_extra_at_equality first_time_agreement"
    )
    for delta in (2, 3):
        for n in range(delta + 1, 8):
            audit(n, delta)
    print("PASS")
