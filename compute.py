#!/usr/bin/env python3
"""Fast computation of a(n), OEIS A403386: closed walks of a rolling die.

  python3 compute.py exact N       a(N), from the proven recurrences
  python3 compute.py mod N P       a(N) mod P, prime 5 <= P < 50, N as large as you like
  python3 compute.py sum N P       a(0) + ... + a(N) mod P, same limits
  python3 compute.py digits N [K]  number of digits and first K digits of a(N)
  python3 compute.py test          check everything against exact values (a few minutes)

Example: python3 compute.py mod 10**18 7

"exact" reads recurrence_T7.txt.  "mod" and "sum" need numpy and use the base-P
digits of 2N; the method is explained in the paper.  "digits" needs mpmath.
"""
import sys
from collections import defaultdict
from functools import lru_cache
from math import comb

sys.setrecursionlimit(10000)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def B2(n):
    return comb(2*n, n)**2


def W_list(N):
    """W(0..N): order-3 recurrence."""
    w = [1, 4, 24]
    for n in range(N - 2):
        w.append(((n + 2)*(19*n*n + 95*n + 118)*w[n + 2]
                  - 24*(4*n**3 + 24*n*n + 46*n + 29)*w[n + 1]
                  + 144*(n + 1)**2*(n + 3)*w[n]) // ((n + 2)*(n + 3)**2))
    return w[:N + 1]


def T_list(N):
    """T(0..N): order-7 recurrence."""
    with open('recurrence_T7.txt') as f:
        R = [[int(c) for c in line.split()][::-1] for line in f if line.strip()]
    t = [3, 12, 84, 672, 5716, 50352, 453792]
    for n in range(N - 6):
        c = []
        for p in R:
            v = 0
            for k in p:
                v = v*n + k
            c.append(v)
        t.append(-sum(c[i]*t[n + i] for i in range(7)) // c[7])
    return t[:N + 1]


def exact_list(N):
    b, out = 1, []
    for n, (w, t) in enumerate(zip(W_list(N), T_list(N))):
        out.append((b*b + 2*w + 3*t)//12)
        b = b*2*(2*n + 1)//(n + 1)
    return out


# ------------------------------------------------ values modulo a prime
def mul(A, B):
    C = defaultdict(int)
    for (a, b, c), u in A.items():
        for (d, e, f), v in B.items():
            C[a + d, b + e, c + f] += u*v
    return {k: v for k, v in C.items() if v}


def lin(*terms):
    C = defaultdict(int)
    for s, A in terms:
        for k, v in A.items():
            C[k] += s*v
    return {k: v for k, v in C.items() if v}


# D = det(I - xM) and 3D - x dD/dx; keys are exponents of (x, xi, eta).
ONE = {(0, 0, 0): 1}
AL, BE = {(0, 1, 0): 1, (0, -1, 0): 1}, {(0, 0, 1): 1, (0, 0, -1): 1}
X, X2 = {(1, 0, 0): 1}, {(2, 0, 0): 1}
U, V = lin((1, ONE), (-1, mul(X, AL))), lin((1, ONE), (-1, mul(X, BE)))
D = lin((1, mul(U, V)), (-1, mul(X2, mul(lin((4, ONE), (-1, mul(AL, AL))), U))),
        (-1, mul(X2, mul(lin((4, ONE), (-1, mul(BE, BE))), V))))
START = lin((3, D), (-1, {k: k[0]*v for k, v in D.items()}))


class Digits:
    """Coefficient of x^(2n), constant in xi and eta, of START/E mod p."""

    def __init__(self, E, p):
        import numpy as np
        self.p, m = p, p - 1
        self.dx, self.dz = max(k[0] for k in E), max(k[1] for k in E)
        c = self.c = self.dz*m
        A = np.zeros((self.dx*m + 1, 2*c + 1, 2*c + 1), dtype=np.int64)
        A[0, c, c] = 1
        for t in range(m):                      # A = E^(p-1) mod p
            r, h = self.dx*t + 1, self.dz*t
            old = A[:r, c - h:c + h + 1, c - h:c + h + 1].copy()
            A[:] = 0
            for (i, j, k), v in E.items():
                A[i:i + r, c - h + j:c + h + 1 + j, c - h + k:c + h + 1 + k] += v*old
            A %= p
        self.A = A

    def step(self, R, d):
        """R -> the part of R*E^(p-1) with exponents (p*a + d, p*b, p*c)."""
        p, c, out = self.p, self.c, {}
        z = range(-self.dz - 1, self.dz + 2)
        for a in range(self.dx + 1):
            for b in z:
                for e in z:
                    s = 0
                    for (i, j, k), v in R.items():
                        q = (p*a + d - i, p*b - j + c, p*e - k + c)
                        if all(0 <= q[t] < self.A.shape[t] for t in range(3)):
                            s += v*int(self.A[q])
                    if s % p:
                        out[a, b, e] = s % p
        return out

    def value(self, n):
        R, N = {k: v % self.p for k, v in START.items() if v % self.p}, 2*n
        while N and R:
            N, d = divmod(N, self.p)
            R = self.step(R, d)
        return R.get((0, 0, 0), 0)


@lru_cache(None)
def table(p, summed):
    return Digits(lin((1, D), (-1, mul(X2, D))) if summed else D, p)


def check_prime(p):
    if not 5 <= p < 50 or any(p % q == 0 for q in range(2, p)):
        raise SystemExit('P must be a prime with 5 <= P < 50')


def a_mod(n, p):
    check_prime(p)
    w = W_list(p - 1)

    def by_digits(g):
        v, m = 1, n
        while m:
            m, d = divmod(m, p)
            v = v*g(d) % p
        return v
    return (by_digits(B2) + 2*by_digits(lambda d: w[d])
            + 3*table(p, False).value(n))*pow(12, -1, p) % p


def sum_mod(n, p):
    check_prime(p)
    w = W_list(p - 1)

    def total(g):                               # sum over 0..n, g digit-multiplicative
        pre = [0]
        for d in range(p):
            pre.append((pre[-1] + g(d)) % p)

        def go(m):                              # (value at m, sum up to m)
            if m < 0:
                return 0, 0
            if m < p:
                return g(m) % p, pre[m + 1]
            q, d = divmod(m, p)
            v, s = go(q)
            return v*g(d) % p, ((s - v)*pre[p] + v*pre[d + 1]) % p
        return go(n)[1]
    return (total(B2) + 2*total(lambda d: w[d])
            + 3*table(p, True).value(n))*pow(12, -1, p) % p


def leading(n, k=20):
    """(number of digits, first k digits).  For n > 400 this uses
    a(n) = B(n)^2/12 * (1 + e) with 0 < e < 11*n*4*(3/4)^n, far below 10^-40."""
    if n <= 400:
        s = str(exact_list(n)[n])
        return len(s), s[:k]
    import mpmath
    k = min(k, 40)
    mpmath.mp.dps = k + 30 + 2*len(str(n))
    N = mpmath.mpf(n)
    lg = (2*(mpmath.loggamma(2*N + 1) - 2*mpmath.loggamma(N + 1)) - mpmath.log(12))/mpmath.log(10)
    e = int(mpmath.floor(lg))
    return e + 1, str(int(mpmath.floor(mpmath.power(10, lg - e + k - 1))))


# Digit patterns of 2n (lowest digit first) that force T(n) = 0 mod p.
KILL = {5: (1, 2, 2, 3, 2, 3), 7: (1, 2, 3, 3), 11: (1, 5, 7, 5), 13: (1, 3, 7, 2, 5),
        17: (1, 13, 0, 1), 19: (0, 1, 2, 13, 9), 23: (0, 1, 2, 5, 20, 19),
        29: (1, 2, 13), 31: (1, 19, 12, 21), 37: (1, 9, 14, 21), 41: (1, 32, 0, 15),
        43: (1, 40, 39, 33), 47: (1, 3, 36, 17)}


def kills(p, word):
    """Is every polynomial reachable from START sent to 0 by the pattern?"""
    E, basis = table(p, False), []

    def new(R):                                 # reduce by the basis; extend it
        R = dict(R)
        for key, B in basis:
            c = R.get(key, 0)
            if c:
                R = {k: v % p for k, v in lin((1, R), (-c, B)).items() if v % p}
        if R:
            key = min(R)
            inv = pow(R[key], -1, p)
            basis.append((key, {k: v*inv % p for k, v in R.items()}))
    new({k: v % p for k, v in START.items() if v % p})
    i = 0
    while i < len(basis):
        for d in range(p):
            new(E.step(basis[i][1], d))
        i += 1
    for _, R in basis:
        for d in word:
            R = E.step(R, d)
        if R:
            return False
    return True


def test():
    N = 600
    a = exact_list(N)
    assert a[:9] == [1, 4, 28, 232, 2108, 20464, 210432, 2286960, 26242524]
    try:
        with open('terms.txt') as f:
            for line in f:
                if line.strip():
                    n, v = map(int, line.split())
                    assert a[n] == v
        print('ok  exact: agrees with terms.txt')
    except FileNotFoundError:
        print('--  terms.txt not found, skipped')
    for p in (5, 7, 11, 13, 17):
        s = 0
        for n in range(N + 1):
            s += a[n]
            assert a_mod(n, p) == a[n] % p and sum_mod(n, p) == s % p
        print('ok  mod and sum: p = %d, n = 0..%d' % (p, N), flush=True)
    for n in (401, 500, 600):
        assert leading(n, 30) == (len(str(a[n])), str(a[n])[:30])
    print('ok  digits: n = 401, 500, 600')
    for p, word in KILL.items():
        assert kills(p, word)
        print('ok  p = %d: digits %s of 2n force T(n) = 0' % (p, word), flush=True)


if __name__ == '__main__':
    num = lambda s: (lambda q: int(q[0])**int(q[1]) if len(q) == 2 else int(s))(s.split('**'))
    arg = sys.argv[1:]
    cmd, v = (arg[0] if arg else ''), [num(s) for s in arg[1:]]
    if cmd == 'exact' and len(v) == 1:
        print(exact_list(v[0])[v[0]])
    elif cmd == 'mod' and len(v) == 2:
        print(a_mod(*v))
    elif cmd == 'sum' and len(v) == 2:
        print(sum_mod(*v))
    elif cmd == 'digits' and len(v) in (1, 2):
        print('%d digits, starting %s' % leading(*v))
    elif cmd == 'test':
        test()
    else:
        sys.exit(__doc__)
