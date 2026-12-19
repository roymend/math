"""Check the unitary divisor manuscript and print its table. Python 3.10+ and NumPy."""
from math import gcd, isqrt, log, prod
import argparse
import numpy as np


def unitary_reference(m):
    """Independent check by trial division and by testing all ordinary divisors."""
    t = m
    pp = []
    p = 2
    while p * p <= t:
        f = 1
        while t % p == 0:
            f *= p
            t //= p
        if f > 1:
            pp.append((p, f))
        p += 1
    if t > 1:
        pp.append((t, t))
    assert m == prod(f for _, f in pp) and m > 1
    P = log(m) if len(pp) == 1 else 0.0
    Lam = log(pp[0][0]) if len(pp) == 1 else 0.0
    z = 0.5 * log(m)
    E = T = 0.0
    for x in range(1, isqrt(m) + 1):
        if m % x or gcd(x, m // x) != 1:
            continue
        for d in (x, m // x):
            a = (-1) ** sum(d % p == 0 for p, _ in pp)
            E += a * abs(z - log(d))
            T += a * max(0.0, z - log(d))
    assert abs(E - 2*T + P) < 2e-11
    if len(pp) % 2 or (len(pp) >= 3 and max(f*f for _, f in pp) >= m):
        assert abs(E) < 2e-11
    if len(pp) == 2:
        assert abs(E - 2*log(min(f for _, f in pp))) < 2e-11
    if len(pp) == 4:
        weights = sorted(log(f) for _, f in pp)
        assert abs(E + 4*min(weights[0], max(0.0, z-weights[-1]))) < 2e-11
    return T, P, Lam, E, len(pp)


def table(N):
    """Return prime list, omega, and the signed squarefree divisors for d<=N."""
    prime = np.ones(N + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(N) + 1):
        if prime[p]:
            prime[p*p::p] = False
    primes = list(map(int, np.flatnonzero(prime)))
    omega = np.zeros(N + 1, dtype=np.int16)
    mu = np.ones(N + 1, dtype=np.int8)
    for p in primes:
        omega[p::p] += 1
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
    terms = [[] for _ in range(N + 1)]
    for a in range(1, N+1):
        b = int(mu[a])
        if b:
            for d in range(a, N+1, a):
                terms[d].append((d*a, b * (-1 if omega[d] % 2 else 1)))
    return primes, terms


def block(start, stop, primes, terms):
    """Compute T,P,Lambda,E,omega on [start, stop) using divisibility conditions."""
    assert start >= 2
    v = np.arange(start, stop, dtype=np.int64)
    logs = np.log(v)
    omega = np.zeros(v.shape, dtype=np.int16)
    prime_powers = []
    for p in primes:
        if p*p >= stop:
            break
        omega[(-start) % p::p] += 1
        pk = p
        while pk < stop:
            v[(-start) % pk::pk] //= p
            if pk != p and pk >= start:
                prime_powers.append((pk-start, log(p)))
            pk *= p
    omega += v > 1
    P = logs * (omega == 1)
    Lam = P.copy()
    for k, z in prime_powers:
        Lam[k] = z
    C = np.zeros(v.shape, dtype=np.int32)
    total = np.zeros(v.shape)
    for d in range(1, isqrt(stop-1)+1):
        # d^2 is a multiple of every ad in the inversion of the unitary condition.
        start_at = max(d*d, start)
        for step, coeff in terms[d]:
            j = start_at - start + (-start_at) % step
            if j < len(v):
                C[j::step] += coeff
                total[j::step] += coeff * log(d)
    T = 0.5 * C * logs - total
    E = 2*T - P
    assert np.max(np.abs(E[omega % 2 == 1]), initial=0.0) < 1e-10
    return T, P, Lam, E, omega


def test(count):
    primes, terms = table(isqrt(count+10))
    for a, b in [(2, count+2), (131, 417), (509, count+2)]:
        assert count >= 600
        computed = np.array(block(a, b, primes, terms))
        direct = np.array([unitary_reference(x) for x in range(a, b)]).T
        np.testing.assert_allclose(computed, direct, atol=1e-10, rtol=0)
    assert abs(unitary_reference(210)[3] + 2*log(4)) < 1e-12
    assert abs(unitary_reference(212)[3] - 2*log(4)) < 1e-12
    print(f"Direct formula and reflection checks passed on 2 through {count+1}.")


def experiment(X, chunk):
    primes, terms = table(isqrt(2*X+2))
    D = {key: 0.0 for key in
         "mass LL EE TT TL LT PE EP PP e22 e24 e44 pos neg".split()}
    twins = 0
    for a in range(X, 2*X, chunk):
        b = min(a+chunk, 2*X)
        T, P, Lam, E, omega = block(a, b+2, primes, terms)
        # Fixed C-infinity bump supported on [1.05,1.95] after scaling.
        t = (np.arange(a,b, dtype=np.float64) / X - 1.5) / 0.45
        z = np.maximum(1.0-t*t, 1e-9)
        W = np.exp(1.0-1.0/z)
        D['mass'] += float(W.sum())
        for k, f, g in [('LL', Lam, Lam), ('EE', E, E), ('TT', T,T),
                         ('TL', T, Lam), ('LT', Lam, T), ('PE', P,E),
                         ('EP', E,P), ('PP',P,P)]:
            D[k] += float((W*f[:-2]*g[2:]).sum())
        twins += int(((Lam[:-2] > 0) & (Lam[:-2] == P[:-2]) &
                      (Lam[2:] > 0) & (Lam[2:] == P[2:])).sum())
        val = W*E[:-2]*E[2:]
        D['pos'] += float(val[val>0].sum())
        D['neg'] -= float(val[val<0].sum())
        left = omega[:-2] == 2
        right = omega[2:] == 2
        D['e22'] += float(val[left & right].sum())
        D['e24'] += float(val[left ^ right].sum())
        D['e44'] += float(val[~left & ~right].sum())
    D = {k: v/D['mass'] for k,v in D.items()}
    gap = D['EE']-D['LL']
    assert abs(D['EE']-D['e22']-D['e24']-D['e44']) < 1e-10
    assert abs(D['EE']-D['pos']+D['neg']) < 1e-10
    assert abs(D['PP']+D['PE']+D['EP']+D['EE']-4*D['TT']) < 1e-10
    print(f"{X:>10} {twins:7} " +
          " ".join(f"{D[k]:9.6f}" for k in 'LL EE TT TL LT e22 e24 e44 pos neg'.split()) +
          f" {gap:10.6f}")
    return D


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    ap = argparse.ArgumentParser()
    ap.add_argument('X', nargs='*', type=int, default=[10_000,100_000,1_000_000])
    ap.add_argument('--chunk', type=int, default=750_000)
    ap.add_argument('--check', type=int, default=10000)
    args = ap.parse_args()
    assert args.chunk >= 1 and min(args.X) >= 100
    test(args.check)
    print("X             twins        LL        EE        TT        TL        LT"
          "       e22       e24       e44       pos       neg      EE-LL")
    for x in args.X:
        experiment(x, args.chunk)
