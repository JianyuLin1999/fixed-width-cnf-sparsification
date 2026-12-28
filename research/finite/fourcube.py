"""Exact checks for sections J through N of the high-confidence paper."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product


BITS = (1, 2, 4, 8)


def faces(q):
    """All nonempty proper restrictions of coordinate faces."""
    result = set()
    for word in product((0, 1, None), repeat=4):
        face = frozenset(p for p in q if all(
            bit is None or bool(p & mask) == bit for bit, mask in zip(word, BITS)
        ))
        if face and face != q:
            result.add(face)
    return result


def geometry(n):
    q = frozenset(range(n))
    zero = [frozenset(p for p in q if not p & b) for b in BITS]
    one = [q - side for side in zero]
    sides = zero + one
    allowed = faces(q)
    small = allowed.difference(sides)
    assert len(allowed) == (80 if n == 16 else 75)
    # Use only the shapes on individual sides. An arbitrary small trace
    # lying on at least one side has to be a whole (possibly cut) face.
    local = [{a & s for s in allowed} | {a, frozenset()} for a in sides]
    survivors = set()
    for size in range(1, 5):
        for items in combinations(q, size):
            s = frozenset(items)
            if any(s <= a for a in sides) and all(
                s & a in legal for a, legal in zip(sides, local)
            ):
                survivors.add(s)
    assert survivors == small
    assert all(sum(s <= a for a in sides) >= 2 for s in small)
    for p in q:
        near = {p ^ b for b in BITS} & q
        assert all(len(s & near) <= 1 for s in allowed if p not in s)
        if n == 16 or p.bit_count() == 2:
            anti = 15 - p
            targets = {anti} | {anti ^ b for b in BITS}
            assert targets <= q
            assert all(not s & targets for s in small if p in s)
    print(n, "labels, sizes and counts of proper faces:", sorted(Counter(map(len, allowed)).items()))
    return q, zero, one, small


def markings(n):
    q, zero, one, small = geometry(n)
    checks = 0
    for word in product((0, 1, None), repeat=4):
        marked = [pair[b] for b, pair in zip(word, zip(zero, one)) if b is not None]
        free = q.difference(*marked)
        if n == 16:
            assert free
            continue
        if word.count(0) < 3:
            assert any(p.bit_count() <= 2 for p in free)
            continue
        for i, b in enumerate(BITS):
            if word.count(0) == 3 and word[i] == 0:
                continue
            p = 15 ^ b
            assert all(p not in a or a == zero[i] for a in marked)
            for s in small:
                if p not in s:
                    continue
                fixed = [j for j, a in enumerate(one) if s <= a]
                assert fixed and all(one[j] not in marked for j in fixed)
                for j in fixed:
                    assert one[j] - zero[i]
                if len(fixed) > 1:
                    continue
                j, = fixed
                assert word[j] == 0 and s == zero[i] & one[j]
                target = p ^ BITS[j]
                assert target.bit_count() == 2
                assert [a for a in zero + one if target in a and not a & s] == [zero[j]]
                checks += 1
    print(n, "labels, consistent markings:", 3**4)
    if n == 15:
        print("Last two-face tests:", checks)


def loads():
    # c counts the effective demands on the common complement.
    rates = {}
    for p, c in ((15, 3), (15, 2), (14, 2), (15, 4), (14, 4)):
        m = F(2*c + p, 2*(p - 8 + c))
        v = c - (c - 1)*m
        assert m >= 1 and v == (p - 7)*m - F(p, 2) and v > F(1, 2)
        rates[p, c] = 1 - 1/(2*v)
    for q, c, limit in ((15, 3, 9), (14, 2, 9), (14, 4, 13)):
        a, d = rates[15, c], rates[q, c]
        assert a >= d >= F(2, 7)
        assert (2 - a + d)**2 <= limit*d
        peak = max(
            (r + s)*(2 - a*max(1, F(r, 4)) - d*max(1, F(s, 4)))
            for r in range(1, 9) for s in range(1, 9) if r + s <= 15
        )
        assert peak <= limit
        assert limit*(3 if c == 4 else 4) + (15 - limit) <= 42
        print("Sides 15 and", q, "with", c, "demands:", a, d, "peak", peak, "bound", limit)


def two_holes(distance):
    """A separate exhaustion of the constraints in L3-L6."""
    q = frozenset(range(16)) - {0, (1 << distance) - 1}
    sides = {(b, val): frozenset(p for p in q if bool(p & b) == val)
             for b in BITS for val in (0, 1)}
    squares = {a & b for a, b in combinations(sides.values(), 2) if a & b}

    def local(s):
        if not any(s <= a for a in sides.values()):
            return False
        for a in sides.values():
            if len(a) < 7:
                continue
            t = s & a
            if len(t) == 2 and (min(t) ^ max(t)).bit_count() != 1:
                return False
            if len(t) >= 3 and (t != s or t not in squares):
                return False
        return True

    small = [s for size in range(1, 5) for t in combinations(sorted(q), size)
             if local(s := frozenset(t))]
    for p in q:
        near = {p ^ b for b in BITS} & q
        assert all(len(s & near) <= 1 for s in small if p not in s)
        assert all(len(s & near) <= 2 for s in small if p in s)
        # Check the extra targets for each missing direction in L4.
        for b in BITS:
            if p ^ b in q:
                continue
            for j in BITS:
                if p ^ j in q:
                    assert any(l != j and p ^ l in q and p ^ b ^ l in q for l in BITS)

    def disjoint_budget(v, s):
        # Test the ordinary neighbors of r. Give each missing direction
        # a target flipping it but no other missing direction. No donor
        # in the list may be able to pay any of these four demands.
        donors = [t for t in small if v in t and t.isdisjoint(s)]
        for r in q:
            if any((x ^ r).bit_count() <= 1 for t in donors for x in t):
                continue
            missing = [b for b in BITS if r ^ b not in q]
            for b in missing:
                side = sides[b, int(bool(r & b))]
                if not any(all(bool((y ^ r) & l) == (b == l) for l in missing)
                           and not any(y in t and t.isdisjoint(side) for t in donors)
                           for y in q):
                    break
            else:
                return True
        return False

    # For a small witness s, store possible sets of whole sides that can
    # serve a target v where all small donors together weigh at most delta.
    pay = {s: [{k for k, a in sides.items() if v in a and a.isdisjoint(s)}
               for v in q - s if disjoint_budget(v, s)] for s in small}
    cases = 0
    for word in product((0, 1, None), repeat=4):
        marks = {(b, val) for b, val in zip(BITS, word) if val is not None}
        for pure in [None, *sorted(set(sides) - marks)]:
            opposite = None if pure is None else (pure[0], 1 - pure[1])
            barred = {opposite} & marks
            possible = [s for s in small if not any(t <= barred for t in pay[s])]
            for available in [None, *(marks if pure is None else barred)]:
                cases += 1
                for p in q - sides.get(available, set()):
                    forced = {p} | {p ^ b for b in BITS if p ^ b in q
                                    and (b, int(bool(p & b))) not in marks | {pure}}
                    if not any(forced <= t for t in possible):
                        break
                else:
                    raise AssertionError((distance, marks, pure, available))
    print("Hole distance", distance, "small candidates", len(small), "cases excluded", cases)


def check_loads(q, bits, charges, unit):
    """Each side demands one unit. A proper subface may pay at most one."""
    sides = {(b, v): frozenset(p for p in q if bool(p & b) == v)
             for b in bits for v in (0, 1)}
    assert all(p in q and b in bits for p, b in charges)

    def load(face):
        return sum(w for (p, b), w in charges.items()
                   if p in face and face <= sides[b, bool(p & b)])

    assert all(load(a) == unit for a in sides.values())
    assert all(load(s) <= unit for s in faces(q))


def three_holes():
    """Test M7 at every triple, transporting the cycle by distance."""
    cycle = (4, 5, 7, 3, 11, 10, 8, 12)
    canonical = [(0, 1, 2), (0, 1, 6), (0, 1, 14), (0, 6, 13)]

    def profile(holes):
        return tuple(sorted((a ^ b).bit_count() for a, b in combinations(holes, 2)))

    representatives = {profile(t): t for t in canonical}
    assert len(representatives) == 4
    cycles = {}
    for holes in canonical:
        for order in permutations(BITS):
            perm = [sum(b for b, bit in zip(order, BITS) if p & bit) for p in range(16)]
            for shift in range(16):
                triple = tuple(sorted(perm[p] ^ shift for p in holes))
                cycles[triple] = tuple(perm[p] ^ shift for p in cycle)
    assert len(cycles) == 448
    count = Counter()
    for holes in combinations(range(16), 3):
        count[profile(holes)] += 1
        q = frozenset(range(16)) - set(holes)
        parity = {p.bit_count() % 2 for p in holes}
        if len(parity) == 1:
            charges = {(p, b): 1 for p in q for b in BITS if p.bit_count() % 2 not in parity}
            check_loads(q, BITS, charges, 4)
        else:
            assert profile(holes) in representatives
            ring = cycles[holes]
            charges = {(p, p ^ ring[(i + step) % 8]): 1
                       for i, p in enumerate(ring) for step in (-1, 1)}
            check_loads(q, BITS, charges, 2)
    assert sum(count.values()) == 560
    print("Three holes, distance profiles:", sorted(count.items()))


def local_splits():
    """The seven-point test of N2 and the unweighted step of N4-N5."""
    q, bits = frozenset(range(7)), BITS[:3]
    charges = {(p, b): 1 for p in q for b in bits
               if p.bit_count() == 1 + bool(p & b)}
    check_loads(q, bits, charges, 2)
    vertices = set(range(6))
    edges = list(combinations(range(6), 2))
    count = 0
    for mask in range(1 << len(edges)):
        adj = [set() for _ in range(6)]
        for i, (p, r) in enumerate(edges):
            if mask & (1 << i):
                adj[p].add(r)
                adj[r].add(p)
        if sum(len(a) <= 2 for a in adj) > 2:
            continue
        if any(adj[p] & adj[r] for p in vertices for r in adj[p]):
            continue
        assert max(map(len, adj)) == 3
        for a in adj:
            if len(a) == 3:
                assert all(adj[p] <= a for p in vertices - a)
        count += 1
    assert count == 100
    print("Seven-point side loads verified. Sparse six-point graphs:", count)


if __name__ == "__main__":
    markings(16)
    markings(15)
    loads()
    for distance in range(1, 5):
        two_holes(distance)
    three_holes()
    local_splits()
