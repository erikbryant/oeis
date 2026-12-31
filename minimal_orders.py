#!/usr/bin/env python3
"""Checks for the smallest orders and for the proof that there is no closed form
(Sections 5.5 and 5.6 of the paper).

  python3 minimal_orders.py

1. Exact: which roots P of F(P, y) collide at each special value of y, and that
   they move apart with different speeds.  The proof uses these facts.
2. Independent of the proof: follows the ten roots numerically around each special
   value and computes the action on the homology of the curve.  This confirms the
   ranks that add up to 7, and that the action is irreducible.
3. Modulo a prime: a recurrence of order 11 for a(n) exists, with degree 73.  No
   recurrence of a smaller order than in the theorem fits, up to the degrees shown.

4. Exact: all eight coefficients of the order-7 recurrence have degree 30, with
   the characteristic polynomial used in the proof that T(n) has no closed form.
   Numerically, that (tau - 1)(tau' - 1) is not zero on H for the loops around
   7/64 and (3 - sqrt 5)/8, as that proof shows.

Exits with status 1 if any check fails.  Requires sympy, mpmath and python-flint.
"""
import sys
from math import comb

import flint
import mpmath
import sympy as sp

P, y, u, t = sp.symbols('P y u t')
QUADRATIC = P**2 - P + 2 - 16*y
SEXTIC = sp.expand(((1 - P)*(1 + P**2) - 4*y*(1 + 2*P))**2 - 4*y*P**2*(1 - 3*P)**2)
F = sp.Poly(sp.expand((1 - 3*P)*(P - 2)*QUADRATIC*SEXTIC), P)
failures = []


def check(text, ok):
    print(('ok    ' if ok else 'FAIL  ') + text, flush=True)
    if not ok:
        failures.append(text)


# ------------------------------------------------------------ 1. exact facts
def collisions():
    disc = sp.factor(F.discriminant())
    simple = (64*y - 7)*(16*y**2 - 12*y + 1)
    rest = y**3*(y - 1)**2*(4*y - 1)**14*(9*y - 1)**12
    check('discriminant of F, with simple zeros at 7/64 and (3 +- sqrt 5)/8',
          sp.simplify(disc/(simple*rest)).is_number)
    check('the leading coefficient of F in P is constant', F.LC().is_number and F.degree() == 10)
    for y0, places in ((sp.Integer(1), {-1: 2}), (sp.Rational(1, 9), {sp.Rational(1, 3): 4}),
                       (sp.Rational(1, 4), {2: 4, 0: 2})):
        special = sp.Poly(F.as_expr().subs(y, y0), P)
        multiple = {}
        for factor, m in special.factor_list()[1]:
            if m > 1:
                multiple[sp.solve(factor.as_expr(), P)[0]] = m
        ok = multiple == places
        for p0, m in places.items():
            local = sp.Poly(sp.expand(F.as_expr().subs({P: p0 + u, y: y0 + t}, simultaneous=True)), u, t)
            low = min(sum(k) for k in local.monoms())
            cone = sum(c*u**k[0] for k, c in local.terms() if sum(k) == low)
            ok &= low == m and sp.degree(cone, u) == m and sp.discriminant(cone, u) != 0
        check('y = %s: roots collide at P = %s and separate with different speeds'
              % (y0, ', '.join('%s (%d roots)' % i for i in places.items())), ok)


# ------------------------------------------- 2. the action on homology, numerically
FN = sp.lambdify(y, F.all_coeffs(), 'mpmath')


def follow(path):
    """Follow the roots for 0 <= s <= 1; return the braid as a list of (i, sign)."""
    turn = mpmath.expjpi(mpmath.mpf('0.137'))
    roots = [r*turn for r in mpmath.polyroots(FN(path(0)), maxsteps=500, extraprec=200)]
    roots.sort(key=lambda r: r.real)
    word, s, step = [], mpmath.mpf(0), mpmath.mpf(1)/256
    while s < 1:
        step = min(step, 1 - s)
        coeffs = FN(path(s + step))
        gap = min(abs(a - b) for i, a in enumerate(roots) for b in roots[:i])
        new = []
        for r in roots:
            z = r/turn
            for _ in range(8):
                value, slope = mpmath.polyval(coeffs, z, derivative=True)
                z -= value/slope
            new.append(z*turn)
        if max(abs(a - b) for a, b in zip(new, roots)) > gap/10:
            step /= 2                   # a root moved too far to be sure of its identity
            continue
        s, step = s + step, step*mpmath.mpf('1.5')
        i = 0
        while i < 9:                    # sort by real part, recording the crossings
            if new[i].real > new[i + 1].real:
                word.append((i, 1 if new[i].imag < new[i + 1].imag else -1))
                new[i], new[i + 1] = new[i + 1], new[i]
                i = max(i - 1, 0)
            else:
                i += 1
        roots = new
    return word


def action(word):
    """Matrix on the span of the chain of nine curves over consecutive roots."""
    pair = lambda i, j: (j == i + 1) - (j == i - 1)
    M = sp.eye(9)
    for i, sign in word:
        # x -> x + sign <x, d_i> d_i, applied after what came before
        E = sp.eye(9)
        for j in range(9):
            E[i, j] += sign*pair(j, i)
        M = M*E                         # later crossings refer to moved curves
    return M


def homology():
    mpmath.mp.dps = 25
    root5 = mpmath.sqrt(5)
    special = [('0', mpmath.mpf(0), 3), ('1', mpmath.mpf(1), 1), ('1/9', mpmath.mpf(1)/9, 1), ('7/64', mpmath.mpf(7)/64, 1),
               ('1/4', mpmath.mpf(1)/4, 2), ('(3-sqrt 5)/8', (3 - root5)/8, 1),
               ('(3+sqrt 5)/8', (3 + root5)/8, 1)]
    base = mpmath.mpc('0.3', '0.4')
    # The chain of nine curves spans H_1 plus the radical of its intersection form.
    form = sp.Matrix(9, 9, lambda i, j: (j == i + 1) - (j == i - 1))
    radical = form.nullspace()[0]
    group, total = [], 0
    for name, c, expected in special:
        near = c + (base - c)/abs(base - c)*mpmath.mpf('0.0008')
        there = lambda s: base + (near - base)*(1 - (1 - s)**4)
        around = lambda s: c + (near - c)*mpmath.expjpi(2*s)
        go = follow(there)
        loop = follow(around)
        back = [(i, -e) for i, e in reversed(go)]
        T = action(go + loop + back)
        assert T.T*form*T == form          # intersection numbers are preserved
        basis = sp.Matrix.hstack(*[sp.eye(9)[:, j] for j in range(8)], radical)
        Q = (basis.inv()*T*basis)
        assert all(Q[i, 8] == 0 for i in range(8))
        Q = Q[:8, :8]
        rank = (Q - sp.eye(8)).rank()
        total += rank if c else 0          # y = 0 does not count for recurrences
        group.append(Q)
        check('action around y = %s: rank of T - 1 is %d' % (name, rank), rank == expected)
    check('the ranks for y other than 0 add up to 7', total == 7)
    span = (group[3] - sp.eye(8)).columnspace()   # the vanishing cycle at 7/64
    span = sp.Matrix.hstack(*span)
    while True:
        bigger = sp.Matrix.hstack(span, *[g*span for g in group])
        bigger = sp.Matrix.hstack(*bigger.columnspace())
        if bigger.shape[1] == span.shape[1]:
            break
        span = bigger
    check('the images of the cycle at y = 7/64 span all of H_1, so the action is irreducible',
          span.shape[1] == 8)
    product = (group[3] - sp.eye(8))*(group[5] - sp.eye(8))
    check('(tau - 1)(tau\' - 1) is not zero for the loops around 7/64 and (3 - sqrt 5)/8',
          product.rank() == 1)


# --------------------------------------------------- 3. searches modulo a prime
PRIME = 1000000007


def load(name):
    with open(name) as f:
        return [[int(x) for x in line.split()] for line in f if line.strip()]


def extend(rec, start, count):
    value = lambda c, k: sum(a*pow(k, i, PRIME) for i, a in enumerate(c))
    s, r = [x % PRIME for x in start], len(rec) - 1
    while len(s) < count:
        k = len(s) - r
        s.append(-sum(value(rec[i], k)*s[k + i] for i in range(r))
                 * pow(value(rec[r], k), -1, PRIME) % PRIME)
    return s


def solutions(s, order, degree):
    """Number of independent recurrences of this order and degree that fit s."""
    unknowns = (order + 1)*(degree + 1)
    rows = []
    for k in range(unknowns + 30):
        row = []
        for i in range(order + 1):
            v = s[k + i]
            for _ in range(degree + 1):
                row.append(v)
                v = v*(k + 1) % PRIME
        rows.append(row)
    return unknowns - flint.nmod_mat(rows, PRIME).rank()


def recurrence_facts():
    n, Z = sp.symbols('n Z')
    rec = load('recurrence_T7.txt')
    degrees = [max(i for i, c in enumerate(row) if c) for row in rec]
    chi = sum(row[30]*Z**j for j, row in enumerate(rec))
    expected = (Z - 1)*(Z - 4)**2*(Z - 9)*(7*Z - 64)*(Z**2 - 12*Z + 16)
    check('order-7 recurrence: all coefficients have degree 30, with the stated '
          'characteristic polynomial',
          degrees == [30]*8 and sp.simplify(chi/expected).is_number)


def searches():
    from compute import W_list, exact_list
    count = 2600
    a = exact_list(20)
    W = W_list(20)
    T = [(12*a[k] - comb(2*k, k)**2 - 2*W[k])//3 for k in range(20)]
    Tm = extend(load('recurrence_T7.txt'), T[:7], count)
    am = extend(load('recurrence_a.txt'), a[:14], count)
    check('a(n) has a recurrence of order 11 and degree 73, but none of degree 72',
          solutions(am, 11, 73) == 1 and solutions(am, 11, 72) == 0)
    check('no recurrence of order 10 for a(n) up to degree 200', solutions(am, 10, 200) == 0)
    check('no recurrence of order 6 for T(n) up to degree 300', solutions(Tm, 6, 300) == 0)


if __name__ == '__main__':
    collisions()
    homology()
    recurrence_facts()
    searches()
    if failures:
        sys.exit('%d checks failed' % len(failures))
    print('All checks passed.')
