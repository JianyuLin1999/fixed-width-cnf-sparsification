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
    """Independent check using local cube faces with two holes."""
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
        # Check the extra targets for each missing direction.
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
    """Check an alternative fractional scheme using parity and induced cycles."""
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
    """The seven-point test and a classification of the sparse pair graphs."""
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


def closures():
    """Translate a present point to zero and try every missing neighbor."""
    counts = Counter()
    for n in (1, 2):
        for lost in combinations(range(1, 16), n):
            q = set(range(16)) - set(lost)
            for d in BITS:
                seen = {0}
                for _ in range(3):
                    seen |= {p | b for p in seen for b in BITS if b != d} & q
                assert len(seen) >= 5
                counts[n, "growth"] += 1
            for e in BITS:
                if e not in q:
                    continue
                options = {}
                for d in BITS:
                    if d in q:
                        options[d] = [d]
                    else:
                        options[d] = [d | b for b in BITS if b not in (d, e)
                                      and b in q and d | b in q]
                    assert options[d]
                for values in product(*options.values()):
                    t = dict(zip(BITS, values))
                    assert all(t[d] & d and t[d] in q for d in BITS)
                    assert all(not t[d] & e for d in BITS if d != e)
                    for i, j in combinations(BITS, 2):
                        # A donor missing zero cannot contain two neighbors.
                        # In any missing direction, its witnessing side
                        # contains all the other targets.
                        if i not in q:
                            assert not t[j] & i
                        if j not in q:
                            assert not t[i] & j
                        if i in q and j in q:
                            assert (t[i], t[j]) == (i, j)
                    counts[n, "targets"] += 1
    for n in (1, 2):
        print(n, "missing, three directions tested", counts[n, "growth"],
              "replacement choices", counts[n, "targets"])


def marked_sides():
    """Only necessary conditions, before the final test at a missing origin."""
    cases = survivors = 0
    for lost in [{0}] + [{0, i} for i in range(1, 16)]:
        q = set(range(16)) - lost
        signs = set(BITS) | {-b for b in BITS}
        through = {p: {b if p & b else -b for b in BITS} for p in range(16)}
        for labels in product((-1, 0, 1), repeat=4):
            marked = {b * i for b, i in zip(BITS, labels) if i}
            for fixed in [None, *sorted(signs - marked)]:
                opens = signs - marked - {fixed}
                possible = marked if fixed is None else marked & {-fixed}
                for available in [None, *sorted(possible)]:
                    cases += 1
                    if any(len(opens & through[p]) >= 3 and available not in through[p]
                           for p in q):
                        continue
                    assert fixed is not None and -fixed in marked
                    assert any(fixed in through[p] and through[p] - {fixed} <= opens
                               for p in lost)
                    survivors += 1
    assert 0 < survivors < cases
    print("Marked-side configurations", cases, "requiring the last test", survivors)


def final_tests():
    """Test every choice of sites, allowing a superset of the small traces."""
    patterns = forks = tests = 0
    for lost in [{0}] + [{0, i} for i in range(1, 16)]:
        points = set(range(16)) - lost
        sides = {sign * b: {p for p in points if bool(p & b) == (sign > 0)}
                 for b in BITS for sign in (-1, 1)}
        assert all(len(sides[b]) >= 7 for b in BITS)

        def possible(trace):
            if not any(trace <= a for a in sides.values()):
                return False
            for b, a in sides.items():
                if len(a) >= 7 and not any(
                    trace & a <= side for c, side in sides.items() if abs(b) != abs(c)
                ):
                    return False
            return True

        small = [s for n in range(1, 5) for t in combinations(sorted(points), n)
                 if possible(s := set(t))]
        for d in BITS:
            found = False
            for e, f, g in permutations(b for b in BITS if b != d):
                q = 15 ^ f
                targets = {d: d | f, e: e | f, f: e, g: f | g}
                if not {q, f, *targets.values()} <= points:
                    continue
                found = True
                patterns += 1
                extra = {e | g, e | f | g} & points
                assert extra
                required = {e, e | f} | extra
                witnesses = [s for s in small if {e, e | f} <= s and s & sides[e] & sides[g]]
                assert any(required <= s for s in witnesses)
                w = {b: sides[b if b == f else -b] for b in BITS}
                assert all(f in w[b] and targets[b] not in w[b] for b in BITS)
                assert all(targets[i] in w[j] or targets[j] in w[i]
                           for i, j in combinations(BITS, 2))
                for s in witnesses:
                    forks += 1
                    assert q not in s
                    assert {b for b, a in sides.items() if q in a and a.isdisjoint(s)} <= {d}
                    for donor in small:
                        if q in donor and donor.isdisjoint(s):
                            assert f not in donor
                            assert donor.isdisjoint(targets.values())
                            tests += 1
            assert found
    assert patterns and forks and tests
    print("Last tests, choices", patterns, "small witnesses", forks,
          "small payments", tests)


def schedules():
    """Construct all tournaments from scratch, with no stored schedule table."""
    labels = (0, 1, 2, 4, 6, 3, 7, 5)

    def point(x):
        return labels[min(x, 15 ^ x)]

    planes = {frozenset((i, j, k, l)) for i, j, k, l in combinations(range(8), 4)
              if i ^ j ^ k ^ l == 0}
    assert len(planes) == 14
    choices = {}
    for directions in product((False, True), repeat=6):
        w = dict(zip(BITS, BITS))
        for (i, j), flip in zip(combinations(BITS, 2), directions):
            if flip:
                w[i] |= j
            else:
                w[j] |= i
        targets = [(b, x) for b in BITS for x in (w[b], 15 ^ w[b])]
        # Regardless of the shape of a donor, two payments are impossible.
        assert all((x ^ y) & (b | c) for (b, x), (c, y) in combinations(targets, 2))
        used = frozenset(point(w[b]) for b in BITS)
        assert len(used) == 4
        choices.setdefault(used, []).append(targets)
    assert planes <= choices.keys()
    checked = 0
    for lost in combinations(range(16), 3):
        forbidden = set(map(point, lost))
        options = [p for p in planes if not p & forbidden]
        assert options
        for p in options:
            for targets in choices[p]:
                assert len({(b, bool(x & b)) for b, x in targets}) == 8
                assert all(x not in lost for _, x in targets)
        sides = [sum(bool(x & b) == sign for x in range(16) if x not in lost)
                 for b in BITS for sign in (False, True)]
        assert min(sides) >= 5 and sum(n - 4 for n in sides) == 20
        checked += 1
    assert checked == 560
    print("Integral schedules, tournaments", sum(map(len, choices.values())),
          "affine planes", len(planes), "triples", checked)


def moments():
    """Recompute the contradiction in the second moment with rational endpoints."""
    floor = 8 + F(33 - 13, 13)
    cap = F(6 * 33, 33 - 13)
    limit = cap - floor
    # 37 M <= 957 u, M > 21 (u + floor) - 198.
    lhs = 13**2 - 33 * 4
    rhs = 33 * (13 - 4 + 20)
    assert (lhs, rhs) == (37, 957)
    required = (21 * floor - 198) * lhs / (rhs - 21 * lhs)
    assert required > limit > 0
    for u in (0, limit):
        assert lhs * (21 * (u + floor) - 198) > rhs * u
    print("Thirteen-row class bound, u must exceed", required, "and be below", limit)


def local_witnesses():
    """Each of six chosen witnesses can hit at most one additional site."""
    count = 0
    for targets in product(range(6), repeat=6):
        hits = Counter(i for j, i in enumerate(targets) if i != j)
        assert sum(hits[i] <= 1 for i in range(6)) >= 3
        count += 1
    # Six different squares incident with a point would give six distinct
    # pairs of neighbors on at most five other labels in the limiting case.
    pairs = list(combinations(range(5), 2))
    stars = 0
    for star in combinations(pairs, 6):
        assert any(set(a).isdisjoint(b) for a, b in combinations(star, 2))
        stars += 1
    print("Six-site witnesses", count, "six-pair families", stars)


if __name__ == "__main__":
    markings(16)
    markings(15)
    loads()
    for distance in range(1, 5):
        two_holes(distance)
    three_holes()
    local_splits()
    closures()
    marked_sides()
    final_tests()
    schedules()
    moments()
    local_witnesses()
