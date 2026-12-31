#!/usr/bin/env python3
"""Checks of the paper's symbolic steps and numerical claims that no other
program covers, of the rule that the main paper never relies on the appendix, and
that the Lean copy of the recurrence for T(n) matches recurrence_T7.txt.

  python3 verify_claims.py

Each line names the claim and the section of the paper it belongs to.  Exits with
status 1 if any check fails.  Requires sympy and mpmath.
"""
import os
import re
import sys
from math import comb

import mpmath
import sympy as sp

from compute import B2, W_list, exact_list, leading

failures = []


def check(text, ok):
    print(('ok    ' if ok else 'FAIL  ') + text, flush=True)
    if not ok:
        failures.append(text)


def valuation(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def primes(lo, hi):
    return [q for q in range(lo, hi) if all(q % r for r in range(2, q))]


# ------------------------------------------------------ structure of the paper
def appendix_rule():
    """The main paper must not rely on the appendix; it may only point to it."""
    here = os.path.dirname(os.path.abspath(__file__))

    def read(name):
        with open(os.path.join(here, name)) as f:
            return re.sub(r'(?<!\\)%.*', '', f.read())
    main, appendix = read('die_walks.tex'), read('appendix.tex')
    defined = set(re.findall(r'\\label\{([^}]*)\}', appendix)) - {'app'}
    used = {label.strip() for group in re.findall(r'ref\{([^}]*)\}', main)
            for label in group.split(',')}
    check('structure: the main paper cites nothing in the appendix'
          + ''.join('; it cites ' + x for x in sorted(defined & used)),
          bool(defined) and not defined & used)


def lean_copy():
    """Lean needs its own copy of the coefficients in recurrence_T7.txt."""
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'recurrence_T7.txt')) as f:
        paper = [[int(c) for c in line.split()] for line in f if line.strip()]
    lean_file = os.path.join(here, 'lean', 'DieWalks', 'RecurrenceCoefficients.lean')
    with open(lean_file, encoding='utf-8') as f:
        found = re.search(r'def recurrenceT\b[^=]*:=\s*\[(.*?\])\s*\]', f.read(), re.S)
    lean = [[int(c) for c in row.split(',')]
            for row in re.findall(r'\[([^\[\]]*)\]', found.group(1))] if found else []
    check('structure: RecurrenceCoefficients.lean matches recurrence_T7.txt',
          len(paper) == 8 and lean == paper)


# ------------------------------------------------------------ symbolic steps
def eigenvalue_bound():
    a, b, mu, s_ = sp.symbols('a b mu s')
    g = (1 + sp.sqrt(5))/2
    st, sf = sp.sqrt(1 - a**2), sp.sqrt(1 - b**2)       # sin(theta), sin(phi)
    M = sp.Matrix([[b, 0, sp.I*st], [0, a, sp.I*sf], [-sp.I*st, -sp.I*sf, 0]])
    p = mu**3 - (a + b)*mu**2 + (a**2 + a*b + b**2 - 2)*mu + a - a**3 + b - b**3
    ok = sp.expand((mu*sp.eye(3) - M).det() - p) == 0
    f = 1 + g*a*b - a**3 + g*a**2 - g*a - b**3 + g*b**2 - g*b
    ok &= sp.simplify(sp.expand(p.subs(mu, g) - f)) == 0
    ok &= sp.expand(sp.diff(p, mu, 2).subs(mu, g) - (6*g - 2*(a + b))) == 0
    low = sp.Rational(3, 4)*s_**2 - 2*g*s_ + 3*g**2 - 2
    ok &= sp.expand(p.diff(mu).subs(mu, g) - low.subs(s_, a + b) - (a - b)**2/4) == 0
    ok &= sp.simplify(low.subs(s_, 2) - (3*g - 1)*(g - 1)) == 0
    ok &= sp.expand(f.subs(a, 1) - b**2*(g - b)) == 0
    ok &= sp.simplify(sp.expand(f.subs(a, -1) - (2 + 2*g*(1 - b) + b**2*(g - b)))) == 0
    ok &= sp.simplify(sp.expand(f.diff(a) - f.diff(b) - (a - b)*(g - 3*(a + b)))) == 0
    ok &= sp.simplify(5*g**2 - 12*g - (5 - 7*g)) == 0 and 5 - 7*g < 0
    roots = sp.solve(3*a**2 - 3*g*a + g, a)
    ok &= all(r.is_positive and sp.simplify(f.subs(b, a).subs(a, r)
                                            - (2 - g + (3 - g)*r)/3) == 0 for r in roots)
    ok &= sp.expand(p.subs({mu: -mu, a: -a, b: -b}) + p) == 0
    check('Sec. 5.1: the steps of the bound |mu| <= golden ratio for the eigenvalues', ok)


def order_three_recurrence():
    x, n = sp.symbols('x n')
    w0, w1, w2 = sp.symbols('w0 w1 w2')             # w, w', w''
    z = 16*x*(1 - 3*x)
    dz, ddz = sp.diff(z, x), sp.diff(z, x, 2)
    f1, f2 = w1/dz, (w2 - w1*ddz/dz)/dz**2          # f_z, f_zz by the chain rule
    q = [sp.expand(-4*(1 - 6*x)**3),
         2592*x**4 - 1728*x**3 + 402*x**2 - 38*x + 1,
         sp.expand(x*(1 - 3*x)*(1 - 4*x)*(1 - 6*x)*(1 - 12*x))]
    hyper = (z*(1 - z)*f2 + (1 - 2*z)*f1 - w0/4)*dz**3/256
    check('Sec. 3.2, step 1: differential equation for w(x)',
          sp.simplify(hyper - q[2]*w2 - q[1]*w1 - q[0]*w0) == 0)

    s = sp.symbols('s0:5')                          # W(n), ..., W(n+4)
    coefficient = 0                                 # of x^(n+3)
    for order, poly in enumerate(q):
        for (k,), c in sp.Poly(poly, x).terms():
            i = n + 3 - k + order
            coefficient += c*sp.prod([i - j for j in range(order)])*s[int(i - n)]
    rec4 = ((n + 4)**2*s[4] - (25*n**2 + 163*n + 268)*s[3]
            + 6*(35*n**2 + 172*n + 216)*s[2] - 144*(5*n**2 + 17*n + 15)*s[1]
            + 864*(n + 1)**2*s[0])
    check('Sec. 3.2, step 2: recurrence of order 4 from the differential equation',
          sp.expand(coefficient - rec4) == 0)

    def L3(m, i):
        return ((m + 2)*(m + 3)**2*s[i + 3] - (m + 2)*(19*m**2 + 95*m + 118)*s[i + 2]
                + 24*(4*m**3 + 24*m**2 + 46*m + 29)*s[i + 1]
                - 144*(m + 1)**2*(m + 3)*s[i])
    check('Sec. 3.2, step 3: order 4 equals (u(n+1) - 6u(n))/(n+3)',
          sp.expand(L3(n + 1, 1) - 6*L3(n, 0) - (n + 3)*rec4) == 0)


def correction_terms():
    t, R = sp.symbols('t', positive=True), sp.Rational          # t = 1/n
    series = {'B(n)^2': (16, [1, -R(1, 4), R(1, 32), R(1, 128), -R(5, 2048)],
                         [-4*(2 + t)**2, (1 + t)**2]),
              'W(n)': (12, [1, -R(1, 6), R(1, 8), R(23, 144), R(1225, 3456)],
                       [-144*(1 + t)**2*(1 + 3*t),
                        24*(4 + 24*t + 46*t**2 + 29*t**3),
                        -(1 + 2*t)*(19 + 95*t + 118*t**2), (1 + 2*t)*(1 + 3*t)**2])}
    for name, (rho, c, rec) in series.items():
        total = 0
        for i, q in enumerate(rec):
            m = t/(1 + i*t)                         # 1/(n+i)
            total += q*rho**i*m/t*sum(ck*m**k for k, ck in enumerate(c))
        rest = sp.series(sp.together(total), t, 0, 6).removeO()
        # A wrong c_k would leave a nonzero coefficient of t^(k+1).
        check('App. A.3: correction terms of ' + name, sp.expand(rest) == 0)


# ------------------------------------------------------------- explicit sums
def explicit_sums():
    W = W_list(80)

    def moment(k):
        return comb(k, k//2) if k % 2 == 0 else 0

    def average(n):                                 # of (alpha^2 - alpha beta + beta^2)^n
        return sum((-1)**k*comb(n, k)*comb(n - k, i)*moment(2*i + k)
                   * moment(2*(n - k - i) + k)
                   for k in range(n + 1) for i in range(n - k + 1))
    ok = True
    for n in range(80):
        ok &= (W[n] == average(n)
               == sum(comb(2*m, m)**2*comb(m, n - m)*(-3)**(n - m)
                      for m in range((n + 1)//2, n + 1)))
    check('Sec. 3.2: average and single sum agree with W(n), n < 80', ok)



# ----------------------------------------------------------- numerical claims
def congruences(a):
    N = 3000
    W = W_list(N)

    def least(p, r):
        return min(valuation(W[m*p**r] - W[m*p**(r - 1)], p) for m in range(1, N//p**r + 1))
    powers = [(p, r) for p in primes(5, 32) for r in range(1, 6) if p**r <= N]
    check('App. A.1: exponent 2r is attained and never less, 5 <= p <= 31, p^r <= 3000',
          all(least(p, r) == 2*r for p, r in powers))
    check('App. A.1: congruence for W modulo 2^(2r), 2^r <= 3000',
          all(least(2, r) >= 2*r for r in range(1, 12)))
    check('App. A.1: W(6) - W(2) = 154992 and nu_5(a(5) - a(1)) = 1',
          W[6] - W[2] == 154992 and W[6] % 9 != W[2] % 9 and valuation(a[5] - a[1], 5) == 1)

    def fits(p):                                    # is a fixed combination possible mod p?
        rows = []
        for n in range(1, N//p + 1):
            v = valuation(n, p)
            quotient = (W[p*n] - W[n])//p**(2 + 2*v)*pow(n//p**v, -2, p)
            rows.append([W[n - 1] % p, W[n] % p, W[n + 1] % p, quotient % p])
        for col in range(3):
            pivot = next((r for r in rows if r[col]), None)
            if pivot is None:
                continue
            rows.remove(pivot)
            inv = pow(pivot[col], -1, p)
            rows = [[(x - r[col]*inv*z) % p for x, z in zip(r, pivot)] for r in rows]
        return all(r[3] == 0 for r in rows)
    check('App. A.2: (W(pn)-W(n))/(pn)^2 is no fixed combination, 5 <= p <= 17',
          not any(fits(p) for p in primes(5, 18)))

    check('App. A.1: a(n) = 2 binomial(2n,n) mod 8, n <= 1000',
          all((a[n] - 2*comb(2*n, n)) % 8 == 0 for n in range(1, 1001)))
    digits, first = leading(10**18, 15)
    check('App. A.3: number of digits and leading digits of a(10^18)',
          digits == 1204119982655924762 and first == '189943510441313')
    check('Sec. 5.1: proportions 0.1584, 0.0842, 0.08333343 after 16, 40, 100 rolls',
          all(abs(mpmath.mpf(a[n])/comb(2*n, n)**2 - x) < e for n, x, e in
              ((8, .1584, 5e-5), (20, .0842, 5e-5), (50, .08333343, 5e-9))))
    check('Sec. 5.1: bound 0 <= a(n) - B(n)^2/12 <= (11/12) 12^n, n <= 1000',
          all(0 <= 12*a[n] - B2(n) <= 11*12**n for n in range(1001)))


if __name__ == '__main__':
    a = exact_list(4000)
    eigenvalue_bound()
    order_three_recurrence()
    correction_terms()
    explicit_sums()
    appendix_rule()
    lean_copy()
    congruences(a)
    if failures:
        sys.exit('%d checks failed' % len(failures))
    print('All checks passed.')
