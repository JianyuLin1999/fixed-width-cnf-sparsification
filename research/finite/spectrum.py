"""Exact checks of cover multiplicities, compression, moving prices and nine optima.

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


def inspect(n, r):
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
                assert m**d <= 2**cheap
                if cheap < 3 * d:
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


if __name__ == "__main__":
    inspect(5, 2)
    inspect(5, 3)
    for rank in range(3, 7):
        moving(rank)
        shared(rank)
    nine()
    print("PASS")
