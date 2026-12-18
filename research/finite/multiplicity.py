"""Exact tests for signed 2-CNF unions on the original variables.

The first calculation searches by solution set and never caps the number of
pieces. The second validates concrete constructions on products of blocks.
No Lean output, generated witnesses or external libraries are used.
"""

import sys
from collections import Counter, deque
from functools import cache
from itertools import combinations, product

if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or newer with assertions enabled")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def evaluate(n, clause):
    """Positive literals are i+1. Negative literals are -(i+1)."""
    return sum(
        1 << x
        for x in range(1 << n)
        if any(bool((x >> (abs(k) - 1)) & 1) == (k > 0) for k in clause)
    )


def all_relations(n):
    # A repeated literal is a unit. A tautology changes no truth table.
    # The empty clause gives only the empty set, never needed in a cover.
    literals = [i * sign for i in range(1, n + 1) for sign in (-1, 1)]
    clauses = [(x,) for x in literals] + [
        (x, y) for x, y in combinations(literals, 2) if abs(x) != abs(y)
    ]
    masks = [evaluate(n, c) for c in clauses]
    universe = (1 << (1 << n)) - 1
    minimum = {universe: 0}
    queue = deque([universe])
    while queue:
        x = queue.popleft()
        for c in masks:
            y = x & c
            if y and y not in minimum:
                minimum[y] = minimum[x] + 1
                queue.append(y)
    return minimum


def counts(target, pieces):
    """Fewest pieces allowing arbitrary overlap or requiring disjointness."""
    through = {point: [] for point in bits(target)}
    for p in pieces:
        if p & target == p:
            for point in bits(p):
                through[point].append(p)
    impossible = target.bit_count() + 1

    @cache
    def search(rest, disjoint):
        if not rest:
            return 0
        pivot = min(bits(rest), key=lambda x: len(through[x]))
        best = impossible
        for p in through[pivot]:
            if not disjoint or p & rest == p:
                best = min(best, 1 + search(rest & ~p, disjoint))
        return best

    # A minimum cover has a private point for each piece, hence at most
    # target.bit_count() pieces even if overlaps are allowed.
    return tuple(
        k if k < impossible else 0 for k in (search(target, False), search(target, True))
    )


def exhaustive():
    n = 4
    tables = all_relations(n)
    assert len(tables) == 4169
    histogram = Counter(tables.values())
    assert [histogram[k] for k in range(7)] == [1, 32, 372, 1776, 1732, 240, 16]
    tight = 0
    for table, m in tables.items():
        delta = abs(sum((-1) ** (p.bit_length() - 1).bit_count() for p in bits(table)))
        if m <= n:
            assert delta * 3 ** (n - m) <= table.bit_count()
            tight += delta * 3 ** (n - m) == table.bit_count()
    print(f"n=4 nonempty_relations={len(tables)} parity_ties_m_le_n={tight}")
    edges = tuple(combinations(range(1, n + 1), 2))
    targets = {}
    for m in range(2, len(edges) + 1):
        for g in combinations(edges, m):
            if len(set().union(*g)) != n:
                continue
            x = (1 << (1 << n)) - 1
            for edge in g:
                x &= evaluate(n, edge)
            assert x not in targets and tables[x] == m
            targets[x] = m
    assert len(targets) == 41
    print("labelled_binary_positive_inputs=41 (0 denotes no cover)")
    expected = [
        {(0, 0): 41},
        {(0, 0): 23, (2, 0): 15},
        {(2, 2): 21, (2, 0): 1},
        {(2, 2): 7},
        {(2, 2): 1},
    ]
    for k, ref in enumerate(expected, start=1):
        pieces = [x for x, m in tables.items() if m <= k]
        frequencies = Counter(counts(x, pieces) for x, m in targets.items() if m > k)
        assert frequencies == ref
        print("budget", k, "strict_reductions", sorted(frequencies.items()))
    clique = next(x for x, m in targets.items() if m == 6)
    low = [p for p, m in tables.items() if m <= 3 and p & clique == p]
    assert Counter(p.bit_count() for p in low) == {2: 4, 3: 6}
    assert all(p & (1 << 15) for p in low)
    print("K4 at budget 3 has ten nonempty sound relations, all contain 1111")


# In this part b=4. In each block, symbol 0 is the all-true assignment.
# Symbol i>0 denotes the position of the unique zero, starting at 1.
PAIRS = [(1, 2), (3, 4)]


def corner(word):
    x = (1 << (4 * len(word))) - 1
    for block, leaf in enumerate(word):
        if leaf:
            x ^= 1 << (4 * block + leaf - 1)
    return 1 << x


def compile_tile(tile):
    n = 4 * len(tile)
    clauses = []
    for j, symbols in enumerate(tile):
        assert len(symbols) == len(set(symbols)) and set(symbols) <= set(range(5))
        assert len(symbols) == 1 or (len(symbols) in (2, 3) and symbols[0] == 0)
        shift = 4 * j
        for k in range(1, 5):
            if k not in symbols:
                clauses.append((shift + k,))
            elif 0 not in symbols:
                clauses.append((-(shift + k),))
        if len(symbols) == 3:
            clauses.append(tuple(shift + k for k in symbols[1:]))
    actual = (1 << (1 << n)) - 1
    for c in clauses:
        actual &= clause_table(n, c)
    # Check equality on all assignments, even those violating the input.
    assert actual == sum(corner(w) for w in product(*tile))
    return actual, len(clauses)


clause_table = cache(evaluate)


def confirm(t, tiles, budget, load):
    counts = Counter()
    universe = sum(corner(w) for w in product(range(5), repeat=t))
    costs = []
    for tile in tiles:
        assert len(tile) == t
        mask, cost = compile_tile(tile)
        counts.update(bits(mask))
        costs.append(cost)
    assert sum(counts) == universe
    assert max(costs) == budget and max(counts.values()) == load
    print("K4 blocks", t, "budget", budget, "pieces", len(costs),
          "load_counts", sorted(Counter(counts.values()).items()))


def together(t):
    for pairs in product(PAIRS, repeat=t):
        yield tuple((0,) + pair for pair in pairs)


def two_layers(t):
    for p, q in [PAIRS, PAIRS[::-1]]:
        alphabet = ((0,) + p, (q[0],), (q[1],))
        for tile in product(alphabet, repeat=t):
            if 2 * tile.count((0,) + p) >= t:
                yield tile


def partition_three():
    # Use the outgoing edge of a Gray cycle to choose the flexible block.
    cycle = ("000", "001", "011", "010", "110", "111", "101", "100")
    for x, y in zip(cycle, cycle[1:] + cycle[:1]):
        axis, = [i for i in range(3) if x[i] != y[i]]
        choices = []
        for i, group in enumerate(x):
            a, b = PAIRS[int(group)]
            choices.append(((0, a, b),) if i == axis else ((a,), (b,)))
        yield from product(*choices)
    # The four unused cube edges have labels *01, *11, 0*0, 1*0.
    for k in range(1, 5):
        yield (0,), (k,), (0, 3, 4)
    for k in (3, 4):
        yield (k,), (0,), (0, 1, 2)
    # On 0*0 the two diagonal cells vary in the first coordinate.
    for a, b in product((1, 2), repeat=2):
        if a == b:
            yield (0, a), (0,), (b,)
        else:
            yield (a,), (0,), (0, b)
    yield (0,), (0,), (0, 3, 4)


if __name__ == "__main__":
    exhaustive()
    for t in (1, 2, 3):
        confirm(t, together(t), 3 * t, 2**t)
    confirm(2, two_layers(2), 7, 2)
    confirm(3, partition_three(), 11, 1)
    print("PASS (finite checks only)")
