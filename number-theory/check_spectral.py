"""Exact arithmetic checks for the shifted divisor manuscript. Python 3.10+.

This is a check of the algebra and finite identities. It does not certify
any analytic input, the passage to a limit, or the novelty of the result.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


def exponents():
    # The closure of the ordered region is the triangle ABC. The target
    # inequalities on each lifted endpoint are affine in u, v. Checking the
    # vertices therefore checks the entire triangle, not a numerical grid.
    A = (F(1, 2), F(1, 2))
    B = (F(1, 2), F(3, 5))
    C = (F(4, 7), F(4, 7))
    for u, v in (A, B, C):
        delta = 4 - 2*u - 5*v
        h = u + v - 1
        sigma = h + delta/4
        assert 0 <= delta <= F(1, 2)
        assert sigma == (2*u - v)/4
        assert 0 <= h <= sigma < u/3
        assert 1 - 3*v/2 - sigma == delta/4
        assert h < sigma or delta == 0
        # z denotes the split length and q denotes the modulus exponent.
        for z, q in ((u, v), (v, u)):
            # kappa=log_X K, b=log_X M. Evaluate both ends of the
            # allowed intervals. All products here are in exponent space.
            for kappa, b in product((0, h), (sigma, z/2)):
                t = z - b
                assert kappa <= b <= t
                free = -h + kappa + max(q+sigma, z, 3*q/2+sigma)
                assert free <= 1 - delta/4
                diagonal = -h + q + t + (kappa+b)/2
                assert diagonal <= 1 - delta/8
                r = 2*b
                n = kappa+b
                assert n <= r
                # Evaluate J^2 independently from its unsimplified formula.
                components = (
                    q + r + q, q + r + t + r,
                    2*q + t + (r+r)/2, 2*t + n + r
                )
                assert components == (2*q+2*b, z+q+3*b,
                                      z+2*q+b, 2*z+kappa+b)
                j2 = max(components)
                assert j2 <= 2 - delta/2
                contribution = -h + (q+t+kappa+b + j2/2)/2
                assert contribution <= 1 - delta/8
        print(f"u={u}, v={v}, Delta={delta}, sigma={sigma}, saving={delta/8}")

    # Boundary segments of the two regions, including the excluded endpoint.
    old = ((F(1, 2), F(7, 12)), (F(7, 13), F(7, 13)))
    assert all(7*u+6*v == 7 and 2*u+5*v < 4 for u, v in old)
    assert min(u+v for u, v in old) == F(14, 13)
    assert min(u+v for u, v in (B, C)) == F(11, 10)
    assert max(2-u-v for u, v in (B, C)) == F(9, 10)
    print("Both orientations, endpoints and comparison passed.")


def convolution():
    """Check the splitting identity on every integer through N."""
    N = 1250
    one = [0]+[1]*N
    mu = [0, 1]+[0]*(N-1)
    for a in range(1, N+1):
        for n in range(2*a, N+1, a):
            mu[n] -= mu[a]

    def convolve(left, right):
        out = [0]*(N+1)
        for i in range(1, N+1):
            if left[i]:
                for j in range(1, N//i+1):
                    out[i*j] += left[i] * right[j]
        return out

    for U in (1, 2, 5, 13, 64, 145):
        short = mu[:U+1]+[0]*(N-U)
        long = [m-a for m, a in zip(mu, short)]
        aa = convolve(one, convolve(short, short))
        bb = convolve(one, convolve(long, long))
        assert mu == [2*a-b+c for a, b, c in zip(short, aa, bb)]
    print("Mobius splitting identity passed.")


def grouping():
    """Compare exact coefficients of every phase in expanded squares.

    Use a formal basis indexed by the residue numerator modulo q. This tests
    the phase identity, both signs, nonunits, and exclusion of (q,ell*r)>1.
    It does not use floating-point exponentials.
    """
    ms, ks = range(5, 11), range(2, 6)
    def weight(m, k):
        return (m % 5 - 2)*(3-k)

    for eta in (-2, -1, 1, 2):
        grouped = defaultdict(int)
        for m, k, v, j in product(ms, ks, ms, ks):
            grouped[m*v, eta*(k*v-j*m)] += weight(m, k)*weight(v, j)
        for q, ell in product(range(2, 38), range(7, 20)):
            if gcd(q, ell) != 1:
                continue
            inner = [(eta*k*pow(ell*m, -1, q) % q, weight(m, k))
                     for m, k in product(ms, ks) if gcd(m, q) == 1]
            direct = [0]*q
            for (s, a), (t, b) in product(inner, repeat=2):
                direct[(s-t) % q] += a*b
            new = [0]*q
            for (r, numerator), c in grouped.items():
                if gcd(ell*r, q) == 1:
                    new[numerator*pow(ell*r, -1, q) % q] += c
            assert direct == new
    print("Grouped phase coefficients passed.")


def progressions():
    for d, e in product(range(1, 35), repeat=2):
        period = lcm(d, e)
        g = gcd(d, e)
        for h in (2, -2):
            sols = [n for n in range(0, period, d) if (n+h) % e == 0]
            if h % g:
                assert not sols
            else:
                a, q = d//g, e//g
                assert sols == [d*(((-h//g)*pow(a, -1, q)) % q)]
    print("Progressions and densities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    exponents()
    convolution()
    grouping()
    progressions()
