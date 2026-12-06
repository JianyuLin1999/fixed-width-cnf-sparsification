#!/usr/bin/env python3
"""Generate positive k-CNF polynomial-block instances in deterministic DIMACS order."""
import argparse
from math import comb, isqrt
import sys


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def field_prime(k, s):
    """Least prime strictly above s**(k+11), as in ExplicitCNF.Scale.fieldPrime."""
    a = s ** (k + 11) + 1
    if a <= 2:
        return 2
    a |= 1
    while not prime(a):
        a += 2
    return a


def choose_ids(h, k):
    """Lexicographic k-subsets of range(h), keeping only k counters."""
    if k > h:
        return
    e = list(range(k))
    while True:
        yield tuple(e)
        i = k - 1
        while i >= 0 and e[i] == h - k + i:
            i -= 1
        if i < 0:
            break
        e[i] += 1
        for j in range(i + 1, k):
            e[j] = e[j-1] + 1


def hole(e, p):
    """Preconditions: p prime, e distinct points, column x encoded as x*p+y."""
    points = [divmod(a, p) for a in e]
    # Avoid hashing so the stated deterministic worst-case bound is literal.
    if any(x == z for i, (x, _) in enumerate(points) for z, _ in points[:i]):
        return True
    v = 0
    for i, (x, y) in enumerate(points):
        d = 1
        for j, (z, _) in enumerate(points):
            if j != i:
                d = (d * (x - z)) % p
        v = (v + y * pow(d, -1, p)) % p
    return v >= p // 2


def emit(p, s, k, t, stream):
    if not 2 <= k <= s <= p or t < 1 or not prime(p):
        raise ValueError('require prime p, 2 <= k <= columns <= p, and blocks >= 1')
    h = s * p
    m = comb(h, k) - (p // 2) * p ** (k - 1) * comb(s, k)
    print('p cnf', t*h, t*m, file=stream)
    for e in choose_ids(h, k):
        if hole(e, p):
            for j in range(t):
                shift = j*h + 1
                print(*(shift + a for a in e), 0, file=stream)


def main():
    # DIMACS uses decimal integers. This offline CLI may deliberately print
    # larger headers than CPython's default digit guard for untrusted input.
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width', required=True, type=int, metavar='K')
    parser.add_argument('--columns', required=True, type=int, metavar='S')
    parser.add_argument('--blocks', type=int, default=1, metavar='T')
    parser.add_argument('--prime', type=int, metavar='P', help='explicit test prime; default: the least prime above S**(K+11)')
    args = parser.parse_args()
    if not 2 <= args.width <= args.columns or args.blocks < 1:
        parser.error('require 2 <= width <= columns and blocks >= 1')
    p = args.prime if args.prime is not None else field_prime(args.width, args.columns)
    try:
        emit(p, args.columns, args.width, args.blocks, sys.stdout)
    except ValueError as ex:
        parser.error(str(ex))


if __name__ == '__main__':
    main()
