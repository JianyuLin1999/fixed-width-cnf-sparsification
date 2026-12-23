"""Small exact checks for projected width two, independent of the Lean code."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def clauses_and_supports():
    # The first two coordinates are observed. Each of the others may be
    # a witness bit or another observed coordinate in a different block.
    cube = list(product((0, 1), repeat=4))
    literals = list(product(range(4), (0, 1)))
    pair = ((0, 1), (1, 1))
    clauses = [c for k in range(3) for c in combinations(literals, k) if c != pair]

    # A subset of the cube is stored as a bit mask on assignments.
    def mask(test):
        return sum(1 << i for i, w in enumerate(cube) if test(w))

    sat = [mask(lambda w: any(w[j] == b for j, b in c)) for c in clauses]
    both_zero = mask(lambda w: w[:2] == (0, 0))
    groups = [[w for w in cube if w[:2] == key] for key in [(0, 1), (1, 0), (1, 1)]]
    total = compatible = tests = 0
    for left, right, free in product(*(subsets(group) for group in groups)):
        if not left or not right:
            continue
        total += 1
        words = left + right + free
        support = mask(lambda w: w in words)
        # The strongest formula using only the allowed clauses and true
        # on these lifts is the intersection of all common clauses.
        models = both_zero
        for accept in sat:
            if support & ~accept == 0:
                models &= accept
        choices = [{w[j] for w in left} & {w[j] for w in right} for j in (2, 3)]
        assert bool(models) == all(choices)
        if all(choices):
            compatible += 1
            for w in words:
                t = (0, 0) + tuple(w[j] if w[j] in c else 1 - w[j]
                                   for j, c in enumerate(choices, 2))
                assert (models >> cube.index(t)) & 1
                tests += 1
    assert total == 15 * 15 * 16 and 0 < compatible < total
    print("Lifted supports without a joint zero, both sides nonempty:", total)
    print("Compatible supports and successful default-word tests:", compatible, tests)
    print("Supports requiring the opposite-forcing exception:", total - compatible)


def sections():
    # A rejected word has no lift. An accepted word can have any chosen
    # lift, even when other words have the same lift.
    words = list(product((0, 1), repeat=2))
    b, d = Fraction(3, 2), Fraction(9, 8)
    indices = list(subsets([0, 1]))
    score = {(bad, blocks, bits): b ** len(set(bad) & set(blocks))
             / 2 ** len(blocks) / d ** len(bits)
             for bad, blocks, bits in product(indices, repeat=3)}
    tables = maximizers = strict = 0
    for lifts in product([None] + words, repeat=len(words)):
        accepted = [j for j in range(4) if lifts[j] is not None]
        if not accepted:
            continue
        tables += 1
        rows = []
        for section in subsets(accepted):
            if not section:
                continue
            for blocks, bits in product(indices, repeat=2):
                if any(len({words[j][k] for j in section}) > 1
                       for k in range(2) if k not in blocks):
                    continue
                if any(len({lifts[j][k] for j in section}) > 1
                       for k in range(2) if k not in bits):
                    continue
                rows.append((section, blocks, bits))
        for bad in indices:
            values = [len(s) * score[bad, i, a] for s, i, a in rows]
            best = max(values)
            if best <= 1:
                continue
            if len(accepted) * b ** len(bad) > 4 * d ** 2:
                strict += 1
                assert len(accepted) * b ** len(bad) <= 4 * 2 ** 2
            for value, (s, i, a) in zip(values, rows):
                if value != best:
                    continue
                maximizers += 1
                assert set(bad) & set(i)
                for data, keys, price in [(words, i, b / 2), (lifts, a, 1 / d)]:
                    for chosen in subsets(keys):
                        counts = Counter(tuple(data[j][k] for k in chosen) for j in s)
                        assert max(counts.values()) <= len(s) * price ** len(chosen)
    assert tables == 5 ** 4 - 1 and strict > 0
    print("Nonempty partial lift tables and maximizing sections tested:", tables, maximizers)
    print("Table and block-set pairs detected only by the smaller charge:", strict)


def packet_bins():
    # Sixteen sources, each incident to two packets in a cycle. Use h=20
    # and t=5. Each bin may cover at most 2h/t sources.
    h, t, c = 20, 5, 2
    sources = list(range(16))
    packets = [{i, (i + 1) % len(sources)} for i in sources]
    assert t * len(sources) >= 3 * h
    assert max(map(len, packets)) * t < h
    assert max(sum(v in p for p in packets) for v in sources) <= c
    bins = [set() for _ in range(t * c)]
    loads = [0] * len(bins)
    for packet in packets:
        i = min(range(len(bins)), key=loads.__getitem__)
        bins[i].update(packet)
        loads[i] += len(packet)
    assert max(loads) * t <= 2 * h
    assert all(t * (len(sources) - len(group)) >= h for group in bins)
    fit = listed = 0
    for letter in subsets(sources):
        triggers = set(letter)
        inside = any(triggers <= packet for packet in packets)
        missed = any(triggers.isdisjoint(set(sources) - group) for group in bins)
        assert not inside or missed
        fit += inside
        listed += missed
    assert 0 < fit <= listed < 2 ** len(sources)
    print("All trigger sets, single-packet sets, sets missing one complement:",
          2 ** len(sources), fit, listed)


if __name__ == "__main__":
    clauses_and_supports()
    sections()
    packet_bins()
