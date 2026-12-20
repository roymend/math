"""Reproduce the finite examples in Frobenius intersections and the extended
Riemann hypothesis, Sections 8.2-8.3, using Python 3.10+ and its standard library.

The two counts use rational prime powers and powers of prime ideal norms,
respectively. They check the normalization in Q and Q(i) for a = 3/2.
These finite tests do not verify the height input or either general inequality.
"""

from math import fsum, isclose, isqrt, log, log1p, pi, sqrt

A = 1.5
C = 1 / A
B = log(A)
R = 1 - C
GAMMA = 0.5772156649015328606

# X, S_Q, S_Q(i), signed discrepancy in Q, signed discrepancy in Q(i).
PRINTED = [
    (10, 1.337392, 1.211319, -0.023391, -0.039433),
    (100, 13.646615, 15.591369, 0.006424, 0.207727),
    (1000, 135.181526, 139.632422, -0.001297, 0.141592),
    (10000, 1350.978637, 1337.738056, -0.006393, -0.138123),
    (100000, 13514.976116, 13467.451739, -0.001882, -0.151953),
]


def primes(limit):
    """Sieve the rational primes at most limit."""
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def rational_powers(ps, x, gaussian):
    """Use the residue field counts and the piecewise formula for the weight."""
    terms = []
    for p in ps:
        if 2*p >= 3*x:
            break
        m, j = p, 1
        while 2*m < 3*x:
            if 3*m > 2*x:
                count = 1
                if gaussian and p != 2:
                    count = 2 if p % 4 == 1 or j % 2 == 0 else 0
                k = 1 - C*x/m if m <= x else x/m - C
                terms.append(log(p) * count * k)
            m *= p
            j += 1
    return fsum(terms)


def prime_ideal_powers(ps, x, gaussian):
    """Instead enumerate prime ideals and integrate the interval overlap."""
    terms = []
    for p in ps:
        if 2*p >= 3*x:
            break
        norms = (p,)
        if gaussian and p != 2:
            norms = (p, p) if p % 4 == 1 else (p*p,)
        for norm in norms:
            m = norm
            while 2*m < 3*x:
                y = m/x
                left, right = max(1, 1/y), min(A, A/y)
                if left < right:
                    terms.append(log(norm) * (1/left - 1/right) / y)
                m *= norm
    return fsum(terms)


def integral(x, sign):
    """Integral of 1/(t + sign*z/x) on [C,1]^2.

    Integrate t first and sum the uniformly convergent logarithm series.
    In the test range x >= 4, the expansion ratio is at most 3/8.
    """
    return B*R + fsum(
        (-sign/x)**k * (A**k - 1) * (1 - C**(k+1)) / (k*(k+1))
        for k in range(1, 55)
    )


def mixed_by_quadrature(x, sign):
    """Independent Simpson check of the one-dimensional integral."""
    steps = 256
    def value(i):
        z = C + R*i/steps
        return B + log1p(sign*z/x) - log1p(sign*z/(C*x))
    return (value(0) + value(steps) + fsum(
        (4 if i % 2 else 2) * value(i) for i in range(1, steps)
    )) * R/(3*steps)


def constants(n, disc, real):
    def ell(t):
        return t * log(t)
    reflected = ell(2) - 2*ell(1 + C) + ell(2*C)
    basic = (2*B*R + R*log(disc)
             + n*((pi/2 - GAMMA - log(2*pi))*R - ell(C) - ell(R)))
    exact = basic - n*pi*R/2 - real*reflected/2
    return basic, exact


def main():
    fields = [("Q", 1, 1, 1), ("Q(i)", 2, 4, 0)]
    ps = primes(3 * max(row[0] for row in PRINTED) // 2)
    for name, n, disc, real in fields:
        g, gs = constants(n, disc, real)
        print(f"{name:>4}   G = {g:.9f}   G* = {gs:.9f}")

    print("     X       S_Q(X)       S_Q(i)(X)      D_Q(X)    D_Q(i)(X)")
    entries = [(4,)] + PRINTED
    for x, *expected in entries:
        minus, plus = (integral(x, s) for s in (-1, 1))
        for signed, value in [(-1, minus), (1, plus)]:
            assert isclose(value, mixed_by_quadrature(x, signed), abs_tol=2e-13,
                           rel_tol=2e-13)
        sums, errors = [], []
        for name, n, disc, real in fields:
            gaussian = name == "Q(i)"
            total = rational_powers(ps, x, gaussian)
            other = prime_ideal_powers(ps, x, gaussian)
            assert isclose(total, other, abs_tol=1e-12, rel_tol=2e-13)
            g, gs = constants(n, disc, real)
            diff = total + n*minus/2 - B*R*(x+1)
            assert abs(diff) <= g * sqrt(x)
            assert abs(diff + real*plus/2) <= gs * sqrt(x)
            sums.append(total)
            errors.append(diff/sqrt(x))
        if expected:
            values = sums + errors
            for value, printed in zip(values, expected, strict=True):
                assert round(value, 6) == printed, (x, value, printed)
            print(f"{x:6d} {sums[0]:13.6f} {sums[1]:15.6f} "
                  f"{errors[0]:11.6f} {errors[1]:12.6f}")
    print("Both counts, both corrections, both bounds and the printed table agree.")


if __name__ == "__main__":
    main()
