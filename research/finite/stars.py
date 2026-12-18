"""Finite checks for the one-clause criterion and the five-block partition.

Every subset of the four-dimensional cube is tested, including relations
that have no 2-CNF description. The second test uses packed truth tables
on twenty variables. The data were found by a finite exact cover search.
No solver, Lean installation or network connection is needed to check them.
"""

import sys
from collections import Counter
from functools import cache
from itertools import combinations, product

if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or newer with assertions enabled")

from multiplicity import all_relations, bits


def union_square(flags):
    """Number of ordered pairs of flagged sets having each possible union."""
    a = flags[:]
    for direction in (1, -1):
        if direction == -1:
            a = [x * x for x in a]
        for bit in bits(len(a) - 1):
            for i in range(len(a)):
                if i & bit:
                    a[i] += direction * a[i ^ bit]
    return a


def partition_check(n):
    tables = all_relations(n)
    through = [[] for _ in range(1 << n)]
    small = {mask for mask, cost in tables.items() if cost < n}
    for mask in small:
        for p in bits(mask):
            through[p.bit_length() - 1].append(mask)
    # Compute feasibility of a partition from the full list of signed
    # formula truth tables. No star restriction is imposed here.
    size = 1 << (1 << n)
    allowed = [0] * size
    allowed[0] = 1
    for s in range(1, size):
        pivot = (s & -s).bit_length() - 1
        allowed[s] = int(any(allowed[s ^ m] for m in through[pivot] if s & m == m))
    two = union_square(allowed)
    assert min(two) >= 0
    # Comparing with the unrestricted union checks the instances where
    # even arbitrarily many layers cannot help.
    interior = [i if i in small else 0 for i in range(size)]
    for bit in bits(size - 1):
        for i in range(size):
            if i & bit:
                interior[i] |= interior[i ^ bit]
    # One-bit neighbourhood in the full cube.
    nbr = [0] * size
    parity = sum(1 << i for i in range(1 << n) if i.bit_count() % 2 == 0)
    for s in range(1, size):
        p = s & -s
        x = p.bit_length() - 1
        nbr[s] = nbr[s ^ p] | sum(1 << (x ^ (1 << i)) for i in range(n))

    def required(s):
        # The images of the two parity classes are disjoint. Hence it is
        # sufficient to examine subsets of each class separately.
        load = 0
        for side in (s & parity, s & ~parity):
            a = side
            while a:
                cap = 2 * (nbr[a] & s).bit_count()
                if not cap:
                    return None
                load = max(load, (a.bit_count() + cap - 1) // cap)
                a = (a - 1) & side
        return load

    hist = Counter()
    for s in range(size):
        if not s:
            value = 0
        elif allowed[s]:
            value = 1
        elif two[s]:
            value = 2
        else:
            assert interior[s] != s
            value = None
        assert required(s) == value
        hist[value] += 1
    print("dimension", n, "all targets", size, "budget", n - 1,
          "loads 0, 1, 2, impossible", *(hist[i] for i in (0, 1, 2, None)))


def products(n):
    # An independent test of refinement at all positive clause savings.
    tables = all_relations(n)
    factors = list(combinations(range(n), 2)) + [(i,) for i in range(n)]
    for saving in range(1, n + 1):
        targets = [m for m, cost in tables.items() if cost + saving <= n]
        atoms = set()
        for row in combinations(factors, saving):
            flat = sum(row, ())
            if len(set(flat)) < len(flat):
                continue
            for base in range(1 << n):
                points = [base]
                for group in row:
                    points += [x ^ (1 << i) for x in points for i in group]
                mask = sum(1 << x for x in points)
                assert tables[mask] + saving <= n
                atoms.add(mask)

        @cache
        def splits(mask):
            if not mask:
                return True
            p = mask & -mask
            return any(splits(mask ^ m) for m in atoms if p & m and m & mask == m)

        assert all(splits(s) for s in targets)
        print("saving", saving, "nonempty relations", len(targets),
              "distinct products", len(atoms))


# A row describes a Cartesian cell in [4]^2 x [3]^3, with letters starting
# at zero. The first two coordinates group the last two leaves. The last
# three coordinates group both pairs of leaves. A fixed group branches into
# singleton choices. A group next to zero expands inside the flexible cell.
TABLE = """\
012 012 0 0 1
012 012 0 0 2
012 012 1 1 2
012 012 2 2 1
012 01 1 0 1
012 01 1 0 2
012 02 0 1 2
012 02 0 2 1
012 03 1 2 1
012 03 2 2 2
01 012 0 2 2
01 012 1 1 0
01 01 0 1 0
01 02 0 2 0
01 03 2 0 2
02 012 1 2 0
02 012 2 0 1
02 01 1 0 0
02 02 2 0 0
02 03 2 2 0
03 012 1 2 2
03 012 2 1 1
03 01 0 0 0
03 02 2 1 0
03 03 2 1 2
012 1 01 2 1
012 1 02 1 2
012 3 02 1 1
01 1 02 2 0
03 2 01 1 1
012 1 2 02 2
012 2 1 02 1
012 2 2 01 2
012 3 1 01 1
012 3 2 02 1
01 1 2 01 0
01 3 0 02 2
02 3 0 02 1
02 3 2 01 0
03 2 0 01 0
03 3 0 02 0
012 2 1 0 02
012 2 2 2 02
012 3 1 1 02
01 3 0 1 02
02 3 1 0 02
03 3 1 2 02
0 01 01 1 1
1 012 01 1 1
1 01 01 0 0
2 012 01 2 2
3 012 02 2 2
3 01 02 0 2
3 02 01 0 1
3 03 01 1 2
1 012 2 01 1
1 03 2 02 0
2 02 0 02 0
2 03 2 01 2
1 012 1 2 02
1 03 2 1 02
2 012 1 1 01
3 012 1 2 01
3 01 0 2 01
3 02 2 0 01
3 03 1 0 02
3 03 2 2 01
1 2 02 01 0
2 1 02 02 0
3 1 01 01 1
3 2 02 01 2
3 3 01 02 1
3 3 02 02 2
2 0 02 1 01
2 1 02 1 01
2 2 02 1 01
2 3 01 2 02
3 0 01 1 01
3 1 02 1 02
3 2 02 2 01
3 3 01 1 01
1 3 0 02 01
1 3 1 02 02
2 3 0 01 02
3 1 1 01 02
3 1 2 02 01
3 2 1 01 02
3 3 2 01 01
"""


def pentad():
    first = {"0": ("0",), "1": ("1",), "2": ("2",), "3": ("3", "4"),
             "01": ("01",), "02": ("02",), "012": ("012",), "03": ("034",)}
    last = {"0": ("0",), "1": ("1", "2"), "2": ("3", "4"),
            "01": ("012",), "02": ("034",)}
    rows = TABLE.splitlines()
    assert len(rows) == 88
    cells = set()
    for row in rows:
        parts = row.split()
        assert len(parts) == 5
        for w in product(*parts):
            assert w not in cells
            cells.add(w)
        yield from product(*((first if i < 2 else last)[s] for i, s in enumerate(parts)))
    assert len(cells) == 4**2 * 3**3


def twenty_bits():
    size = 1 << 20
    universe = (1 << size) - 1
    variables = []
    for i in range(20):
        if i < 3:
            lit = bytes([(0xAA, 0xCC, 0xF0)[i]])
        else:
            run = 1 << (i - 3)
            lit = bytes(run) + bytes([255]) * run
        variables.append(int.from_bytes(lit * (size // (8 * len(lit))), "little"))
    target = universe
    for j in range(5):
        for a, b in combinations(variables[4 * j:4 * j + 4], 2):
            target &= a | b
    assert target.bit_count() == 5**5
    actual = 0
    frequencies = Counter()
    for cell in pentad():
        mask = universe
        cost = 0
        for j, letters in enumerate(cell):
            x = {str(i + 1): variables[4 * j + i] for i in range(4)}
            for k, truth in x.items():
                if k not in letters:
                    mask &= truth
                    cost += 1
                elif "0" not in letters:
                    mask &= universe ^ truth
                    cost += 1
            if len(letters) == 3:
                mask &= x[letters[1]] | x[letters[2]]
                cost += 1
        assert cost == 18 and mask & actual == 0
        actual |= mask
        frequencies[mask.bit_count()] += 1
    assert actual == target and sum(frequencies.values()) == 382
    assert 3**(20 - 17) * 3**5 > 5**5
    print("variables 20 assignments", size, "budget 18 disjoint pieces by size",
          sorted(frequencies.items()), "total solutions", actual.bit_count())


if __name__ == "__main__":
    partition_check(4)
    products(4)
    twenty_bits()
    print("PASS (finite checks only)")
