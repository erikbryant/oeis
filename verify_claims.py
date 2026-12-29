#!/usr/bin/env python3
"""Checks of the paper's symbolic steps and numerical claims that no other
program covers.

  python3 verify_claims.py

Each line names the claim and the section of the paper it belongs to.  Exits with
status 1 if any check fails.  Requires sympy and mpmath.
"""
import sys
from collections import defaultdict
from math import comb, factorial

import mpmath
import sympy as sp

from compute import B2, W_list, a_mod, exact_list, leading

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


# ------------------------------------------------------------ symbolic steps
def eigenvalue_bound():
    X, Y, Z = sp.symbols('X Y Z')
    g = (1 + sp.sqrt(5))/2
    delta = (g**2*(X + Y + Z)**2 - sp.sqrt(5)*(Y**2 + 4*X*Z)
             - (1 + g/2)*(X**2 + 4*Y*Z))
    alpha, beta = (55*sp.sqrt(5) - 125)/4, 15 - 5*sp.sqrt(5)
    square = (g*Z - Y/g - 3*X/g**2)**2 + X*(alpha*X + beta*Y)
    check('Sec. 3: completing the square in the bound for the eigenvalues of M^2',
          sp.simplify(sp.expand(delta - square)) == 0)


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
    check('Sec. 4, step 1: differential equation for w(x)',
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
    check('Sec. 4, step 2: recurrence of order 4 from the differential equation',
          sp.expand(coefficient - rec4) == 0)

    def L3(m, i):
        return ((m + 2)*(m + 3)**2*s[i + 3] - (m + 2)*(19*m**2 + 95*m + 118)*s[i + 2]
                + 24*(4*m**3 + 24*m**2 + 46*m + 29)*s[i + 1]
                - 144*(m + 1)**2*(m + 3)*s[i])
    check('Sec. 4, step 3: order 4 equals (u(n+1) - 6u(n))/(n+3)',
          sp.expand(L3(n + 1, 1) - 6*L3(n, 0) - (n + 3)*rec4) == 0)


def curve_facts():
    P, y, u, w = sp.symbols('P y u w')
    F = ((1 - 3*P)*(P - 2)*(P**2 - P + 2 - 16*y)
         * (((1 - P)*(1 + P**2) - 4*y*(1 + 2*P))**2 - 4*y*P**2*(1 - 3*P)**2))
    R = sp.Rational
    cones = [((R(1, 3), R(1, 9)), -R(400, 243)*u*(u + 3*w)*(u + 48*w)*(2*u + 15*w)),
             ((2, R(1, 4)), -200*u*(u - 5*w)*(u - 2*w)*(3*u - 16*w))]
    ok = True
    for (p0, y0), cone in cones:
        terms = sp.Poly(sp.expand(F.subs({P: p0 + u, y: y0 + w})), u, w).terms()
        low = sum(c*u**i*w**j for (i, j), c in terms if i + j <= 4)
        ok &= sp.expand(low - cone) == 0
    check('Sec. 6: F vanishes to order 4 at Q_1 and Q_2, with the stated cones', ok)

    g, Q0 = (1 - 3*P)*(P - 2)*(P**2 - P + 2), (1 - P)*(1 + P**2)
    roots = [(sp.Integer(1), sp.Integer(2)), (sp.I, -3 - sp.I), (-sp.I, -3 + sp.I)]
    ok = all(sp.expand(r**2 - g.subs(P, s)) == 0 for s, r in roots)

    def V0(h):
        return sp.simplify(2*sum((h/sp.diff(Q0, P)).subs(P, s)/r for s, r in roots))
    ok &= [V0(P**k) for k in range(4)] == [R(-7, 10), R(-9, 10), R(-3, 10), R(-1, 10)]
    check('Sec. 6: values V_0(1), V_0(P), V_0(P^2), V_0(P^3)', ok)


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
        check('Sec. 6: correction terms of ' + name, sp.expand(rest) == 0)


# ------------------------------------------------------------- explicit sums
def S(j, q):
    return factorial(2*j)*factorial(2*q)//(factorial(j)*factorial(q)*factorial(j + q))


def rising(r, m):                                   # binomial(r+m-1, m), as in the paper
    return 1 if m == 0 else 0 if r == 0 else comb(r + m - 1, m)


def quadruples(n):
    return ((j, k, p, n - j - k - p) for j in range(n + 1) for k in range(n + 1 - j)
            for p in range(n + 1 - j - k))


def face_counts(N):
    """T_z(n) and T_x(n) for n <= N, counted roll by roll with signed face labels."""
    walks = {(0, 0, (1, 2, 3)): 1}                  # (top, north, east)
    tz, tx = [], []
    for step in range(2*N + 1):
        if step % 2 == 0:
            home = [(s, c) for (x, y, s), c in walks.items() if x == y == 0]
            tz.append(sum(c*((s[0] == 1) - (s[0] == -1)) for s, c in home))
            tx.append(sum(c*((s[2] == 3) - (s[2] == -3)) for s, c in home))
        new = defaultdict(int)
        for (x, y, (t, n, e)), c in walks.items():
            new[x, y + 1, (-n, t, e)] += c
            new[x, y - 1, (n, -t, e)] += c
            new[x + 1, y, (-e, n, t)] += c
            new[x - 1, y, (e, n, -t)] += c
        walks = new
    return tz, tx


def explicit_sums():
    W = W_list(80)

    def moment(k):
        return comb(k, k//2) if k % 2 == 0 else 0

    def average(n):                                 # of (alpha^2 - alpha beta + beta^2)^n
        return sum((-1)**k*comb(n, k)*comb(n - k, i)*moment(2*i + k)
                   * moment(2*(n - k - i) + k)
                   for k in range(n + 1) for i in range(n - k + 1))
    c = [1, 1]
    for k in range(2, 80):
        c.append(((2*k - 1)*c[-1] + 3*(k - 1)*c[-2])//k)
    ok = True
    for n in range(80):
        ok &= (W[n] == average(n)
               == sum(comb(n, k)*3**(n - k)*c[k]**2 for k in range(n + 1))
               == sum(comb(2*m, m)**2*comb(m, n - m)*(-3)**(n - m)
                      for m in range((n + 1)//2, n + 1)))
    check('Sec. 4: average, trinomial and single sums agree with W(n), n < 80', ok)

    tz, tx = face_counts(7)
    ok = tz == [sum(comb(j + k, j)*rising(j, 2*p)*rising(k, 2*q)*S(j, q)*S(k, p)
                    for j, k, p, q in quadruples(n)) for n in range(8)]
    ok &= tz[:6] == [1, 4, 28, 224, 1900, 16656] and tx[:6] == [1, 4, 28, 224, 1908, 16848]
    check('Sec. 5: T_z(n) and T_x(n) against a direct count, n <= 7', ok)

    H = [4*sum(comb(j + k, j)*comb(j + 2*p, 2*p)*rising(k, 2*q)*S(j, q)*S(k, p)
               for j, k, p, q in quadruples(n)) for n in range(37)]
    check('Sec. 6: H(0..5), 7 | H(36) and 17 | H(15)',
          H[:6] == [4*h for h in (1, 6, 44, 356, 3036, 26736)]
          and H[36] % 7 == 0 and H[15] % 17 == 0)


# ----------------------------------------------------------- numerical claims
def return_times(a):
    mp = mpmath.mp
    mp.dps = 30
    N = 4000
    u = [mpmath.mpf(a[n])/mpmath.mpf(16)**n for n in range(N + 1)]
    v = [float(x) for x in u[:501]]
    first, q = [0.0], [1.0]                         # first returns; no return in 2n rolls
    for n in range(1, 501):
        first.append(v[n] - sum(first[k]*v[n - k] for k in range(1, n)))
        q.append(q[-1] - first[n])
    ok = all(abs(1 - q[n] - x) < 6e-4 for n, x in ((1, .25), (5, .328), (50, .354), (500, .378)))
    check('Sec. 6: probability of a return within 2, 10, 100, 1000 rolls', ok)

    lower = mpmath.fsum(u) + mpmath.log(mpmath.mpf(5)*10**10/(N + 1))/48
    check('Sec. 6: return within 10^11 rolls with probability at least 1/2', lower >= 2)

    e = mpmath.fsum(u[n] - 1/(12*mp.pi*n) for n in range(1, N + 1)) - 1/(48*mp.pi*N)
    c = mp.euler + 12*mp.pi*(1 + e)
    ok = abs(c - mpmath.mpf('54.3605')) < 5e-5
    ok &= all(abs(12*mp.pi/(mpmath.log(n) + c) - q[n]) < 1e-3 for n in (50, 500))
    ok &= abs(q[50] - .6462) < 6e-5 and abs(q[500] - .6220) < 6e-5
    median, ninety = (2*mpmath.exp(12*mp.pi/x - c) for x in (mpmath.mpf(1)/2, mpmath.mpf(1)/10))
    ok &= 2.65e9 < median < 2.75e9 and 2.5e140 < ninety < 3.5e140
    check('Sec. 6: constant c = 54.3605, median and 90% return times', ok)


def congruences(a):
    N = 3000
    W = W_list(N)

    def least(p, r):
        return min(valuation(W[m*p**r] - W[m*p**(r - 1)], p) for m in range(1, N//p**r + 1))
    powers = [(p, r) for p in primes(5, 32) for r in range(1, 6) if p**r <= N]
    check('Sec. 6: exponent 2r is attained and never less, 5 <= p <= 31, p^r <= 3000',
          all(least(p, r) == 2*r for p, r in powers))
    check('Sec. 6: congruence for W modulo 2^(2r), 2^r <= 3000',
          all(least(2, r) >= 2*r for r in range(1, 12)))
    check('Sec. 6: W(6) - W(2) = 154992 and nu_5(a(5) - a(1)) = 1',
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
    check('Sec. 7: (W(pn)-W(n))/(pn)^2 is no fixed combination, 5 <= p <= 17',
          not any(fits(p) for p in primes(5, 18)))

    check('Sec. 6: a(n) = 2 binomial(2n,n) mod 8 and log-convexity, n <= 1000',
          all((a[n] - 2*comb(2*n, n)) % 8 == 0 and a[n]**2 <= a[n - 1]*a[n + 1]
              for n in range(1, 1001)))
    value = 13211380
    check('Sec. 6: a(10^18) modulo 5*7*11*13*17*19*23',
          all(a_mod(10**18, p) == value % p for p in primes(5, 24)))
    digits, first = leading(10**18, 15)
    check('Sec. 6: number of digits and leading digits of a(10^18)',
          digits == 1204119982655924762 and first == '189943510441313')
    ratio = a[30]*12*30*mpmath.pi/mpmath.mpf(16)**30
    check('Sec. 3: a(30) agrees with 16^n/(12 pi n) to about 1%', .985 < ratio < 1)
    check('Sec. 3: bound 0 <= a(n) - B(n)^2/12 <= (11/12) 12^n, n <= 1000',
          all(0 <= 12*a[n] - B2(n) <= 11*12**n for n in range(1001)))


# --------------------------------------------------------- tours of the 8x8 board
def closed_tours(size):
    """(number of closed tours, number that restore the cube), undirected.

    The board is scanned cell by cell.  Every edge that crosses the boundary of
    the scanned region belongs to a path inside it; the state records which
    boundary edges are the two ends of one path, and the net rotation of the
    cube along that path, both edges included."""
    def roll(s, d):                                 # signed (top, north, east)
        t, n, e = s
        return {'N': (-n, t, e), 'S': (n, -t, e), 'E': (-e, n, t), 'W': (e, n, -t)}[d]
    start = (1, 2, 3)
    group, index = [start], {start: 0}
    for g in group:
        for d in 'NSEW':
            h = roll(g, d)
            if h not in index:
                index[h] = len(group)
                group.append(h)

    def compose(g, h):                              # first g, then h
        return index[tuple((1 if x > 0 else -1)*group[g][abs(x) - 1] for x in group[h])]
    order = range(len(group))
    table = [[compose(g, h) for h in order] for g in order]
    # Faces are labels, so a roll d after the state g is compose(g, d).
    inverse = [next(h for h in order if table[g][h] == 0) for g in order]
    R = {d: index[roll(start, d)] for d in 'NSEW'}
    assert all(index[roll(group[g], d)] == table[g][R[d]] for g in order for d in 'NSEW')

    total = restored = 0
    # Slots 0..size-1 are the edges below each column; slot size is the edge to the
    # right of the last cell.  A slot holds None or (partner slot, rotation from here
    # to the partner).
    states = {(None,)*(size + 1): 1}
    for row in range(size):
        for col in range(size):
            new = defaultdict(int)
            for state, count in states.items():
                left, up = state[size], state[col]
                base = list(state)
                base[size] = base[col] = None

                def put(slot, partner, g):
                    base[slot], base[partner] = (partner, g), (slot, inverse[g])
                right, down = col + 1 < size, row + 1 < size
                if left and up:
                    if left[0] == col:              # the path closes
                        if (row, col) == (size - 1, size - 1):
                            total += count
                            restored += count*(left[1] == 0)
                        continue
                    # partner of left -> left edge -> this cell -> up edge -> partner of up
                    put(left[0], up[0], table[inverse[left[1]]][up[1]])
                    new[tuple(base)] += count
                elif left or up:
                    partner, g = left or up
                    for slot, d, free in ((size, 'E', right), (col, 'S', down)):
                        if free:
                            saved = list(base)
                            put(partner, slot, table[inverse[g]][R[d]])
                            new[tuple(base)] += count
                            base[:] = saved
                elif right and down:                # in from the right, out below
                    put(size, col, table[R['W']][R['S']])
                    new[tuple(base)] += count
            states = new
    return total, restored


def tours():
    check('Sec. 1: closed tours of the 8x8 board: 4638576, of which 422242 restore the cube',
          closed_tours(8) == (4638576, 422242))


if __name__ == '__main__':
    a = exact_list(4000)
    eigenvalue_bound()
    order_three_recurrence()
    curve_facts()
    correction_terms()
    explicit_sums()
    return_times(a)
    congruences(a)
    tours()
    if failures:
        sys.exit('%d checks failed' % len(failures))
    print('All checks passed.')
