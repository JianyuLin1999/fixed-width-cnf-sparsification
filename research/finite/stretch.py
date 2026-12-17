#!/usr/bin/env python3
"""Independent checks of the variable-length encoding on five vertices.
Use integer numerators for every event. The small parameters stress the
combinatorial part, separate from the asymptotic estimates of the paper.
"""

from collections import Counter

n = 5
allsets = range(1 << n)
single = [1 << i for i in range(n)]
size = [bin(x).count("1") for x in allsets]


def sub(a, b):
    return (a & b) == a


subs = [[y for y in allsets if sub(y, x)] for x in allsets]


def clutters(prefix=(), pool=tuple(range(1, 1 << n))):
    yield prefix
    for i, e in enumerate(pool):
        yield from clutters(
            prefix + (e,), tuple(d for d in pool[i + 1 :] if not sub(e, d))
        )


def run(num, den, base):
    # Arrival probabilities num/den, cutoff c=1/base.
    mass = [num ** size[x] * (den - num) ** (n - size[x]) for x in allsets]
    nf, legal_count, na, check, growing, soft, rejected = [0] * 7
    counts = Counter()
    for H in clutters():
        nf += 1
        ok = [all(not sub(e, x) for e in H) for x in allsets]
        z = [sum(mass[y] for y in allsets if ok[x | y]) for x in allsets]
        records = set()
        for x in allsets:
            assert ok[x] == (z[x] != 0)
            if not ok[x]:
                continue
            legal_count += 1
            family = set(e & ~x for e in H)
            active = [
                f for f in family if not any(d != f and sub(d, f) for d in family)
            ]
            for f in active:
                assert f and not ok[x | f]
                na += 1
                admissible = {u for u in subs[f] if z[x | u] * base ** size[u] >= z[x]}
                assert 0 in admissible and f not in admissible
                for s in range(size[f]):
                    if any(u not in admissible and size[u] <= s for u in subs[f]):
                        rejected += 1
                        continue
                    for u in admissible:
                        if any(sub(u, v) and v != u for v in admissible):
                            continue
                        y, t = x | u, f & ~u
                        assert ok[y] and not ok[y | t]
                        assert s <= size[u] and 1 <= size[t] <= size[f] - s
                        for a in single:
                            if a & t:
                                assert z[y | a] * base < z[y]
                                soft += bool(z[y | a])
                        decoder_edge = next(e for e in H if sub(e, y | t))
                        assert sub(f, decoder_edge) and y & ~f == x
                        key = s, y, t, f
                        assert key not in records
                        records.add(key)
                        check += 1
                        growing += size[u] > s
                        counts[size[t]] += 1
    assert nf == 7580 and na > 0 and growing > 0
    print("arrival", num, den, "cutoff 1/", base)
    print("clutters", nf, "legal pairs", legal_count, "marked differences", na)
    print("records", check, "lengths", sorted(counts.items()))
    print(
        "moved more than s",
        growing,
        "legal but suppressed extensions",
        soft,
        "rejected size choices",
        rejected,
    )
    return counts, soft


if __name__ == "__main__":
    a, _ = run(1, 2, 8)
    b, c = run(4095, 4096, 8)
    assert b[2] > 0 and c > 0
    print("PASS")
