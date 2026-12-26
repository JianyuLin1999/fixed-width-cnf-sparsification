"""Exact checks of cover multiplicities, compression, moving prices and graph counts.

Vertices and tests use bit masks. All vertex weights have denominator d.
The set-cover calculation uses units of 1/d**r. At time d*log(2) the
independent sample has rational probabilities, even on moving examples.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod


def parts(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask


def bits(mask):
    while mask:
        i = (mask & -mask).bit_length() - 1
        yield i
        mask ^= 1 << i


def systems(n, r):
    """One representative of every orbit of labelled rank-at-most-r clutters."""
    universe = range(1 << n)
    antichains = [()]
    for e in universe:
        if 1 <= e.bit_count() <= r:
            antichains += [h + (e,) for h in antichains if all(a & e != a for a in h)]
    perm = [tuple(sum(1 << p[i] for i in bits(e)) for e in universe)
            for p in permutations(range(n))]
    unseen = set(antichains)
    for h in antichains:
        if h in unseen:
            orbit = {tuple(sorted(p[e] for e in h)) for p in perm}
            assert orbit <= unseen
            unseen.difference_update(orbit)
            yield h, len(orbit)
    assert not unseen


@cache
def choices(h):
    """For each possible first unpaid edge, list its tests and their coverage."""
    return tuple(tuple((s, sum(1 << j for j, f in enumerate(h) if f & s == s))
                       for s in parts(e)) for e in h)


def costs(w, r, d):
    return {s: prod(w[i] for i in bits(s)) * d ** (r - s.bit_count())
            for s in range(1, 1 << len(w)) if s.bit_count() <= r}


def price(h, bill):
    options = choices(h)

    @cache
    def minimum(unpaid):
        if not unpaid:
            return 0
        i = (unpaid & -unpaid).bit_length() - 1
        return min(bill[s] + minimum(unpaid & ~got) for s, got in options[i])

    value = minimum((1 << len(h)) - 1)
    minimum.cache_clear()
    return value


def masses(w):
    return [sum(w[i] for i in bits(s)) for s in range(1 << len(w))]


@cache
def covers(h, n):
    return tuple(s for s in range(1 << n) if all(s & e for e in h))


def legal_numerator(all_covers, w):
    # Complementing the legal sample gives a vertex cover.
    full = (1 << len(w)) - 1
    return sum(prod((1 << w[i]) - 1 for i in bits(full ^ s)) for s in all_covers)


@cache
def row_system(rows, full, r):
    # The row system uses only positive, nonempty profiles. Remove redundant edges.
    edges = []
    for s in range(1, 1 << len(rows)):
        if s.bit_count() > r or any(e & s == e for e in edges):
            continue
        union = 0
        for j in bits(s):
            union |= rows[j]
        if union == full:
            edges.append(s)
    return tuple(edges)


def compress(opt, w, r, d, value, witness=()):
    labels = [sum(1 << j for j, c in enumerate(opt) if c >> v & 1)
              for v in range(len(w))]
    weights = Counter()
    for key, a in zip(labels, w):
        if key:
            weights[key] += a
    rows = tuple(sorted(weights))
    u = tuple(weights[key] for key in rows)
    h = row_system(rows, (1 << len(opt)) - 1, r)
    lower = h
    if witness:
        # The full table can have 2**r-1 edges. Use a subfamily certificate
        # for the lower bound, and all columns for the matching upper bound.
        lower = tuple(sum(1 << rows.index(key) for key in {labels[i] for i in bits(e)} if key)
                      for e in witness)
        assert all(any(s & e == s for s in h) for e in lower)
    assert price(lower, costs(u, r, d)) == value
    for j in range(len(opt)):
        col = sum(1 << i for i, key in enumerate(rows) if key >> j & 1)
        assert col in covers(h, len(rows))
        assert sum(u[i] for i in bits(col)) * d ** (r - 1) == value


def light_checks(h, w, r, value, vertex, stats):
    """At t = 2 log(2) check the power law and the actual projected example."""
    light = sum(1 << i for i, a in enumerate(w) if a < 2)
    depth = max(((e & light).bit_count() for e in h), default=0)
    if depth > 2:
        return
    scale = 2**r
    z = Fraction(legal_numerator(vertex, w), 1 << sum(w))
    q = 1 - Fraction(3, 4)**r
    if depth <= 1:
        assert z**scale <= q**value
        stats["power"] += 1
        if value <= scale:
            # Compare with a single edge of weights value/scale, 1, ..., 1.
            u = Fraction(3, 4)**(r-1)
            a = (z-1+u)/u
            assert a <= 0 or a**(scale//2) * 2**value <= 1
            stats["fractional"] += 1
    if value <= scale:
        assert z**scale <= q**value
        stats["two"] += 1
    for d in range(max(1, depth), r):
        # Light projections, completed by nested prefixes of d fresh unit points.
        def project(e):
            p = e & light
            return p | (((1 << (d-p.bit_count()))-1) << len(w))

        reduced = tuple(sorted({project(e) for e in h}))
        weights = w + (2,)*d
        cost = price(reduced, costs(weights, d, 2))
        assert cost * scale >= min(value, scale) * 2**d
        num = legal_numerator(covers(reduced, len(weights)), weights)
        projected = Fraction(num, 1 << sum(weights))
        assert 1-z >= Fraction(3, 4)**(r-d) * (1-projected)
        stats["nested"] += 1
        stats["strict"] += cost * scale > min(value, scale) * 2**d


def domination():
    """List independent sets directly on each labelled simple graph through n=6."""
    graphs = tests = substantial = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        full = (1 << n) - 1
        members = [list(bits(s)) for s in range(full+1)]
        for mask in range(1 << len(pairs)):
            adj = [0]*n
            for j in bits(mask):
                a, b = pairs[j]
                adj[a] |= 1 << b
                adj[b] |= 1 << a
            freq = [[0]*(n+1) for _ in range(n+1)]
            for s in range(full+1):
                if any(adj[v] & s for v in members[s]):
                    continue
                t = min(((adj[v] & s).bit_count() for v in members[full ^ s]),
                        default=n)
                for k in range(1, t+1):
                    freq[k][n-len(members[s])] += 1
            for k in range(1, n+1):
                count = 0
                for d in range(n+1):
                    count += freq[k][d]
                    # The floor estimate for k above the proved range is a test.
                    assert count <= 2**(d//k)
                    tests += 1
                assert count**k * 100**n <= 179**n
                substantial += count >= 2
            graphs += 1
    assert graphs == 33868
    print("simple graphs", graphs, "complement tests", tests,
          "order tests with at least two sets", substantial)


def inspect(n, r):
    stats = Counter()
    d = 2
    samples = []
    for w in product((1, 2, 3), repeat=n):
        samples.append((w, costs(w, r, d), masses(w)))
    labelled = orbits = instances = mixed = compressed = many = peak = 0
    for h, multiplicity in systems(n, r):
        labelled += multiplicity
        orbits += 1
        vertex = covers(h, n)
        for w, bill, mu in samples:
            instances += 1
            value = price(h, bill)
            light_checks(h, w, r, value, vertex, stats)
            cheap = min(mu[s] for s in vertex)
            assert cheap * d ** (r - 1) >= value
            if cheap * d ** (r - 1) > value:
                mixed += 1
                continue
            opt = tuple(s for s in vertex if mu[s] == cheap)
            m = len(opt)
            peak = max(peak, m)
            assert all(mu[a & ~b] >= d for a in opt for b in opt if a != b)
            if cheap < d:
                assert m == 1
            if r == 2:
                assert m <= 2 ** (cheap // d)
            if r == 3 and d <= cheap and 7 * cheap <= 11 * d:
                assert m <= (3 if 2 * cheap < 3 * d else 4)
                if m == 4 and 2 * cheap == 3 * d:
                    degrees = [sum(bool(a & b) for b in opt if a != b) for a in opt]
                    assert sorted(degrees) == [1, 1, 1, 3]
            compress(opt, w, r, d, value)
            compressed += 1
            many += m >= 2
            # First two inclusion-exclusion terms at the actual directed gap 1.
            assert legal_numerator(vertex, w) * 2**d >= (
                m * 2**d - comb(m, 2)
            ) * 2 ** (sum(w) - cheap)
    assert mixed + compressed == instances and many
    print("rank", r, "vertices", n, "labelled", labelled, "orbits", orbits,
          "weighted representatives", instances)
    print("mixed strictly cheaper", mixed, "compressed", compressed,
          "multiple pure optima", many, "max multiplicity", peak)
    print("light vertices", dict(sorted(stats.items())))


def moving(r):
    """The r teeth. Enumerate all samples and all tests independently."""
    m = r - 1
    center = (1 << r) - 1
    h = tuple((1 << i) | ((center ^ (1 << i)) << r) for i in range(r))
    designated = (center,) + tuple((1 << i) | (1 << (i + r)) for i in range(r))
    vertex = covers(h, 2 * r)
    assert all(s in vertex for s in designated)
    tests = 0
    for multiplier in (4, 8, 16, 32, 64):
        d = m * multiplier
        for gap in range(multiplier // 2 + 1):
            c = d + multiplier - gap
            w = (c - d,) * m + (c - d + m * gap,) + (d,) * r
            value = c * d**m
            assert price(h, costs(w, r, d)) == value
            mu = masses(w)
            assert [mu[s] for s in designated] == [c] * r + [c + m * gap]
            assert all(4 * mu[a & ~b] >= d for a in designated for b in designated if a != b)
            optimum = {s for s in vertex if mu[s] == c}
            assert optimum == set(designated if gap == 0 else designated[:-1])
            compress(sorted(optimum), w, r, d, value, h if r >= 5 else ())
            normalized = Fraction(legal_numerator(vertex, w), 2 ** (sum(w) - c))
            prediction = r + Fraction(1, 2 ** (m * gap))
            # Exact expression by the number of absent unit-weight vertices.
            y = Fraction(1, 2**d)
            multiple = 1 - (1 - y)**r - r * y * (1 - y)**m
            assert normalized == (1 - y)**r + (1 - y)**m * (prediction - 1) + 2**c * multiple
            error = normalized - prediction
            assert -Fraction(comb(r + 1, 2), 2 ** (d // 4)) <= error
            assert error <= Fraction(comb(r, 2), 2 ** (2 * d - c))
            tests += 1
    print("rank", r, "moving prices", tests, "exact rational comparisons")


def shared(r):
    """Section 21.1. Sum over all orders, using integer units of d**(-r)."""
    count = 0
    d = 4 * r
    indices = tuple(range(r))
    orders = list(permutations(indices))
    for profile in product(range(3), repeat=r):
        # Pair i,j is shared and has integer weight 1 or 2.
        edges = {(i, j): 1 + (profile[i] + profile[j]) % 2
                 for i in indices for j in range(i)}
        mass = [sum(w for e, w in edges.items() if i in e) for i in indices]
        slack = [int(p == 2) for p in profile]
        private = [d - a + b for a, b in zip(mass, slack)]
        assert 0 < min(private) and sum(slack) <= min(private)
        total = 0
        for order in orders:
            factor = 1
            for j, i in enumerate(order):
                later = order[j + 1:]
                added = sum(edges[max(i, k), min(i, k)] for k in later)
                total += factor * added * d**len(later)
                factor *= private[i]
        assert total < len(orders) * d**r
        count += 1
    print("rank", r, "private and shared profiles", count, "all orders", len(orders))


# Each row gives required patterns, excluded patterns, then linear terms.
# Digits index the nine optima. "S" denotes d(S), "S>i" subtracts the
# charge from S to i, and "*k" indicates multiplicity.
RULES = {
    "fork": (
        "1234 789 689 679", "",
        "-1 -2 -3 -4 -5*2 6*2 7*2 8*2 9*4 123 124 134 234 1234>5*4 789>1 789>2 789>3 "
        "789>4 789>5*2 789>6*2 689>7*4 679>1 679>2 679>3 679>4 679>5*2 679>8*2"),
    "cycle": (
        "1234 789 689 589", "",
        "89 789>5 689>7 589>6"),
    "chain": (
        "1234 5678 569 789 579", "",
        "5 -6 7 -8 9*2 12346*2 568 678 1234>8*2 5678>9*2 569>7*2 789>5*2 579>1 579>2 "
        "579>3 579>4 579>6 579>8"),
    "cross": (
        "1234 789 689 567 1289", "",
        "89 789>2 689>7 1289>6"),
    "link": (
        "1234 789 689 567 579", "1289 1389 2389 1489 2489 3489",
        "7*2 123 124 134 234 567*2 1234>5*2 1234>6*2 1234>8*2 1234>9*2 789>5*2 567>1 "
        "567>2 567>3 567>4 567>8*2 567>9*2 579>6*2"),
    "split": (
        "1234 789 689 567", "568 578 569 579 1289 1389 2389 1489 2489 3489 589",
        "-2 -5 6 7 8 9 123*2 124*2 134*2 234*2 1234>5*7 1234>6 1234>7 1234>8*3 "
        "1234>9*3 789>2 789>5 789>6 689>2 689>5 689>7 567>2 567>8 567>9"),
    "opposite": (
        "1234 5678 569 789", "579 679 589 689",
        "56*2 78*2 1234>9*2 5678>1 5678>2 5678>3 5678>4 5678>9*2 569>8*2 789>5*2"),
    "side": (
        "1234 5678", "149 249 349 589 689 789",
        "123 567 1234>8 1234>9 5678>4 5678>9"),
}


def parse_rules():
    labels = frozenset("123456789")
    rules = {}
    for name, (positive, negative, terms) in RULES.items():
        yes = frozenset(map(frozenset, positive.split()))
        no = frozenset(map(frozenset, negative.split()))
        assert not yes & no and all(0 < len(s) <= 4 and s <= labels for s in yes | no)
        rules[name] = yes, no
        entries = []
        cost = gain = 0
        for term in terms.split():
            var, _, mult = term.partition("*")
            k = int(mult or "1")
            assert k > 0
            arg, _, i = var.partition(">")
            s = frozenset(arg.lstrip("-"))
            assert s and s <= labels
            if i:
                assert i in labels - s and s in yes and not arg.startswith("-")
                gain += k
                entries.append((s, i, -k))
            else:
                if arg.startswith("-"):
                    assert len(s) == 1
                    k = -k
                cost += k
                gain += k * min(3, (len(s) - 1).bit_length())
                entries.append((s, "", k))
        assert cost > 0 and gain == 4 * cost
        compatible = 0
        for row in subsets(sorted(labels)):
            if len(row) > 4 or row in no:
                continue
            if any(row != s and len(row & s) > 2 for s in yes):
                continue
            compatible += 1
            assert sum(k for s, i, k in entries
                       if not row & s and (not i or i in row)) >= 0
        print("nine", name, "cost", cost, "gain", gain, "compatible rows", compatible)
    return rules


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def relabel(rules, labels):
    rename = dict(zip("123456789", labels, strict=True))

    def image(family):
        return frozenset(frozenset(rename[x] for x in s) for s in family)

    return {(image(yes), image(no)) for yes, no in rules}


def all_cases(required, varying, orbits):
    """Do not infer absence outside the specified varying positions."""
    universe = required | varying
    choices = [(yes - required, no) for yes, no in orbits
               if yes <= universe and no <= varying]
    return ((mask, any(yes <= mask and not no & mask for yes, no in choices))
            for mask in subsets(sorted(varying, key=sorted)))


def nine():
    rules = parse_rules()
    a, b, j = "1234", "5678", "56789"
    orbits = set()
    for p, q in product(permutations(a), permutations(j)):
        orbits.update(relabel(rules.values(), p + q))
    # Eliminate the negative conditions of these two rules by case splits.
    for name in ("split", "opposite"):
        required, varying = rules[name]
        assert all(blocked for _, blocked in all_cases(required, varying, orbits))
        print("nine", name, "refinements", 2 ** len(varying))
        for q in permutations(j):
            orbits.update(relabel([(required, frozenset())], tuple(a) + q))

    # With no other disjoint four-set, every four of J contain a triple.
    left = frozenset([frozenset(a)])
    triples = frozenset(map(frozenset, combinations(j, 3)))
    n = 0
    for mask, blocked in all_cases(left, triples, orbits):
        n += 1
        assert blocked or any(all(x in t for t in mask) for x in j)
    print("nine one block", n, "triple families")

    # With two blocks, each triple disjoint from one block contains label 9.
    # Include the same rules with the roles of the blocks exchanged.
    both = left | {frozenset(b)}
    pairs = frozenset(frozenset((x, y, "9")) for block in (a, b)
                      for x, y in combinations(block, 2))
    orbits.update(relabel(orbits, b + a + "9"))
    n = 0
    for _, blocked in all_cases(both, pairs, orbits):
        n += 1
        assert blocked
    print("nine two blocks", n, "pairs of triple families")


def unit_components(h, w, d):
    """Count the complete bipartite components or reject an incorrect side."""
    adj = [set() for _ in w]
    for edge in h:
        if edge.bit_count() != 2:
            return None
        i, j = bits(edge)
        adj[i].add(j)
        adj[j].add(i)
    active = {i for i in range(len(w)) if adj[i]}
    count = 0
    while active:
        i = min(active)
        left, right = adj[i], adj[min(adj[i])]
        if left & right:
            return None
        for side, other in ((left, right), (right, left)):
            if sum(w[v] for v in side) != d or any(adj[v] != other for v in side):
                return None
        active -= left | right
        count += 1
    return count


def integer_cases():
    # At time 2 log(2), one unit pair contributes 7/16 to avoidance.
    cases = exact = positive = 0
    for h, _ in systems(5, 2):
        vc = covers(h, 5)
        for w in product((1, 2, 3), repeat=5):
            m, rest = divmod(price(h, costs(w, 2, 2)), 4)
            if rest:
                continue
            mu = masses(w)
            n = sum(mu[s] == 2*m for s in vc)
            z = legal_numerator(vc, w)
            assert (n == 2**m) == (unit_components(h, w, 2) == m)
            assert (n == 2**m) == (z * 16**m == (1 << sum(w)) * 7**m)
            cases += 1
            exact += n == 2**m
            positive += n == 2**m and m > 0
    print("integer graph cases", cases, "full count", exact, "positive price", positive)


def row_families():
    # Independent of the graph test. A row is the set of labels omitting a site.
    # Try every support with four labels and a common weight 1/d on its rows.
    valid = unequal = pairs = gaps = 0
    full = 15
    triples = traces = restrictions = drops = 0
    for mask in range(1, 1 << 14):
        rows = [i+1 for i in bits(mask)]
        columns = [sum(1 << j for j, p in enumerate(rows) if (p >> i & 1) == 0)
                   for i in range(4)]
        if len(set(columns)) < 4:
            continue
        # Every restriction only weakens the unit condition.
        dmax = min(sum((p & q) == 0 and q >> i & 1 for q in rows)
                   for p in rows for i in bits(full ^ p))
        if not dmax:
            continue
        weights = [c.bit_count() for c in columns]
        disjoint = [(p, q) for p in rows for q in rows if (p & q) == 0]
        largest = max((p | q).bit_count() for p, q in disjoint)
        for d in range(1, dmax + 1):
            valid += 1
            unequal += min(weights) != max(weights)
            z = max(weights)
            # Measure cap and variation from the columns independently.
            # The joint exponent is (10*z(S)+V(S))/12, in weight units.
            joint = {}
            for s in parts(full):
                union, common = 0, (1 << len(rows)) - 1
                for i in bits(s):
                    union |= columns[i]
                    common &= columns[i]
                cap = z - common.bit_count()
                living = (union ^ common).bit_count()
                exponent = 10*cap + living
                assert s.bit_count()**(12*d) <= 2**exponent
                joint[s] = cap, exponent
                restrictions += 1
            for s, (cap, exponent) in joint.items():
                for p, copies in Counter(r & s for r in rows).items():
                    if p == 0 or p == s:
                        continue
                    subcap, subexponent = joint[p]
                    cost = sum(not (p & r) and bool(s & r) for r in rows)
                    assert cap - subcap == cost >= d
                    assert subexponent + 11*cost + copies <= exponent
                    drops += 1
            # Count the extra common mass of a triple intersection directly.
            for p, q, r in permutations(rows, 3):
                common = p & q & r
                if not (common and p & ~q and q & ~r and r & ~p):
                    continue
                assert sum((u & common) == 0 for u in rows) >= 3*d
                triples += 1
            for p in rows:
                pool = [r for r in rows if not (p & r)]
                outside = full ^ p
                for i in bits(outside):
                    through = [r for r in pool if r >> i & 1]
                    for s in parts(outside):
                        largest_trace = max((s & r).bit_count() for r in through)
                        assert (2*d-len(pool))*s.bit_count() <= d*largest_trace
                        traces += 1
            assert 4**d <= 2**z
            if largest < 4:
                # Square and raise to d to remove all roots from the gap estimate.
                assert 8**(2*d) * 2**(3*d) <= 5**(2*d) * 2**(2*z)
                gaps += 1
            for p, q in disjoint:
                if (p | q).bit_count() != largest:
                    continue
                x = sum((r & p) == 0 for r in rows)
                b = q.bit_count()
                assert 4*d <= p.bit_count()*d+x*b
                if largest < 4:
                    y = sum((r & q) == 0 for r in rows)
                    # Real-exponent intersection bound in Section 23.7.
                    lhs = max(0, (2*d-x)*b)
                    assert lhs**d * 2**(y+d) <= d**d * 2**z
                pairs += 1
    assert unequal and gaps and triples and traces
    print('joint exponent restrictions', restrictions, 'row drops', drops)
    print('trace tests', traces, 'cyclic intersections', triples)
    print("row families", valid, "unequal costs", unequal,
          "largest ordered pairs", pairs, "no complementary pair", gaps)


def plateau_samples():
    # Use disjoint edges of two points, and a compulsory singleton when needed.
    cases = 0
    for m in range(9):
        for d in (5, 7, 9, 10):
            for extra in range(4*d//9+1):
                h = tuple(3 << (2*i) for i in range(m))
                optimum = {sum(1 << (2*i+j) for i, j in enumerate(word))
                           for word in product((0, 1), repeat=m)}
                w = (d,)*(2*m)
                if extra:
                    bit = 1 << len(w)
                    h += (bit,)
                    optimum = {c | bit for c in optimum}
                    w += (extra,)
                # Each component has its own tests. Enumerate them locally.
                base = (d, d)
                bill = sum(price((3,), costs(base, 2, d)) for _ in range(m)) + extra*d
                assert bill == (m*d+extra)*d and len(optimum) == 2**m
                assert all(all(c & e for e in h) and sum(w[i] for i in bits(c)) == m*d+extra
                           for c in optimum)
                cases += 1
    print("integer intervals", cases, "through price 76/9")


if __name__ == "__main__":
    inspect(5, 2)
    inspect(5, 3)
    for rank in range(3, 7):
        moving(rank)
        shared(rank)
    nine()
    integer_cases()
    row_families()
    plateau_samples()
    domination()
    print("PASS")
