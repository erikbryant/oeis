#!/usr/bin/env python3
"""Fast computation of a(n), OEIS A403386: closed walks of a rolling die.

  python3 compute.py exact N       a(N), from the proven recurrences
  python3 compute.py digits N [K]  number of digits and first K digits of a(N)
  python3 compute.py test          check everything against exact values

Example: python3 compute.py digits 10**18

"exact" reads recurrence_T7.txt.  "digits" needs mpmath.
"""
import os
import sys
from math import comb

sys.setrecursionlimit(10000)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


HERE = os.path.dirname(os.path.abspath(__file__))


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
    with open(os.path.join(HERE, 'recurrence_T7.txt')) as f:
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


def test():
    N = 600
    a = exact_list(N)
    assert a[:9] == [1, 4, 28, 232, 2108, 20464, 210432, 2286960, 26242524]
    try:
        with open(os.path.join(HERE, 'terms.txt')) as f:
            for line in f:
                if line.strip():
                    n, v = map(int, line.split())
                    assert a[n] == v
        print('ok  exact: agrees with terms.txt')
    except FileNotFoundError:
        print('--  terms.txt not found, skipped')
    for n in (401, 500, 600):
        assert leading(n, 30) == (len(str(a[n])), str(a[n])[:30])
    print('ok  digits: n = 401, 500, 600')


if __name__ == '__main__':
    num = lambda s: (lambda q: int(q[0])**int(q[1]) if len(q) == 2 else int(s))(s.split('**'))
    arg = sys.argv[1:]
    cmd, v = (arg[0] if arg else ''), [num(s) for s in arg[1:]]
    if cmd == 'exact' and len(v) == 1:
        print(exact_list(v[0])[v[0]])
    elif cmd == 'digits' and len(v) in (1, 2):
        print('%d digits, starting %s' % leading(*v))
    elif cmd == 'test':
        test()
    else:
        sys.exit(__doc__)
