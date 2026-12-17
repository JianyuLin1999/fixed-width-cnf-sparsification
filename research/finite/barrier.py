#!/usr/bin/env python3
"""Independent tests for the two-block example. Standard library only.
The small rational check concerns the maximization of a ratio. The
large-instance test uses the actual intensities and polynomial bounds.
"""

from decimal import ROUND_CEILING, getcontext
from decimal import Decimal as R
from functools import lru_cache
from math import comb

getcontext().prec = 100


def exact():
    # Legal sets on W of size 4 and D of size 2, s=2, k=4.
    # Odds 1 and 4 are test parameters outside the asymptotic regime.
    faces = [
        x
        for x in range(64)
        if bin(x & 15).count("1") <= 2 or (x < 16 and bin(x).count("1") == 3)
    ]
    faces.sort(key=lambda f: bin(f).count("1"))
    weights = [44 * 4 ** bin(x).count("1") - 2825 for x in faces]
    down = [sum(1 << j for j, y in enumerate(faces) if y & x == y) for x in faces]

    @lru_cache(None)
    def visit(mask):
        # For every downset in this induced subposet: count, max weight, ties.
        if not mask:
            return 1, 0, 1
        i = mask.bit_length() - 1
        below = mask & down[i]
        n1, a, u = visit(mask ^ (1 << i))
        n2, b, v = visit(mask ^ below)
        b += sum(weights[j] for j in range(i + 1) if below >> j & 1)
        return n1 + n2, max(a, b), u * (a >= b) + v * (b >= a)

    n, v, t = visit((1 << len(faces)) - 1)
    assert sum(w for w, x in zip(weights, faces) if bin(x & 15).count("1") <= 2) == 0
    assert (v, t) == (0, 2)  # empty downset and the proposed optimizer
    print("exact downset check:", n, "downsets including empty")
    print(
        "unique nonempty maximizer with core polynomial ratio 113/11, full ratio 2825/44"
    )


def big():
    # Compare the EMPTY-prefix contribution to a separate upper
    # bound on the ENTIRE denominator. Cancel the common factor B(W).
    p = R(1) / 2
    t = 3 * p / 4
    a = p / 4
    u = p / 4
    q = a / 1024
    oa, ot, ou = [x.exp() - 1 for x in (a, t, u)]
    k, s, m = 4, 2, 1
    print("k=4 s=2 p=1/2 a=1/8 q=1/8192 t=3/8")
    print("log10(n)   d   lower ratio (finite sum)    lower ratio (coarse)")
    for exponent in (12, 24, 48, 64, 96, 128, 160):
        n = 10**exponent
        z = (a * n / k).sqrt()
        d = int(
            ((R(12) ** k * z ** (2 * m)).ln() / (p / 2)).to_integral_value(
                rounding=ROUND_CEILING
            )
        )

        def P(x, l):
            return sum(comb(n, i) * x**i for i in range(l + 1))

        r0 = P(ot, s) / P(ou, s)
        raw = r0 * comb(n, k) * q**k
        assert z >= 4 and t + a == p and 2 * k <= q * n and d <= n
        assert R(12) ** k * z ** (2 * m) <= (p * d / 2).exp()
        assert (a * d).exp() <= R(8) ** k * z**m
        denom = (
            R(12) ** k
            * (a * d).exp()
            * (P(oa, s) + (-(t - u) * d).exp() * P(oa, k - 1))
        )
        gap = raw / denom / (q * (n + d))
        simple = z**m / (8192 * (a / q)) ** k
        assert gap >= simple
        print("%8d %5d %20.6E %24.6E" % (exponent, d, gap, simple))
    assert simple > 10**47


def stages():
    # Verify the plan inequalities and support bounds on finite prefixes.
    count = 0
    for h in range(1, 14):
        for ell in range(0, 80):
            k = 1
            for i in range(h):
                j = max(1, ell - i)
                for _ in range(min(2**i, j)):
                    delta = 1 if j > 2**i else min(k, 1 + (k // j))
                    r = k + delta
                    assert (
                        k < r <= 2 * k and j * (r - k - 1) <= r and 2**ell <= 2**j * r
                    )
                    active = [a for a in range(h) if 2**a < r and k < 2 ** (a + 1)]
                    assert len(active) <= 2
                    k = r
                    count += 1
                assert k >= 2 ** (i + 1)

            def cost(c):
                return sum(min(2**i, max(1, c - i)) for i in range(h))

            assert h <= cost(ell) <= min(2**h - 1, h + ell * min(ell, h))
            assert cost(ell + 5) <= 6 * cost(ell)
            assert cost(ell) >= min(h // 2, ell // 3) ** 2
    print("finite schedule check:", count, "transitions")


if __name__ == "__main__":
    exact()
    big()
    stages()
