#!/usr/bin/env python3
"""Divisibility certificates for primes LO <= p < HI (LO >= 7).

  python3 certify.py 7 420 > certificates.txt

Each output line "p m case" gives an m with at most two base-p digits, leading
digit at least (p+1)/2, and p | H(m).  By the reduction theorem in Appendix A
of the paper, such an m implies p | T(n) for almost all n.  The case is "a" if
p | W(r) for some r < p, so that p | a(n) for almost all n, and "b" if not, so
that p | a(n) for almost no n.

H(m) = V_m(e), e = (1-3P)(2-P), is computed modulo p from the coefficients of
F^((p-1)/2) by the recursion V_{pm+r}(h) = V_m(Gamma_r h).  To recheck a single
certificate, run the program for that prime alone (python3 certify.py 31 32).
Exits with status 1 if a prime has no certificate.  Requires python-flint.
"""
import sys

import flint

from compute import W_list

# Polynomials in the space P_3 are lists of coefficients of these monomials P^a y^b.
MONOMIALS = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)]


def power_of_F(p):
    """Coefficients of F^((p-1)/2) mod p, as a dict {(i, j): c} for c P^i y^j."""
    P, y = flint.nmod_mpoly_ctx.get(('P', 'y'), modulus=p).gens()
    F = ((1 - 3*P)*(P - 2)*(P*P - P + 2 - 16*y)
         * (((1 - P)*(1 + P*P) - 4*y*(1 + 2*P))**2 - 4*y*P*P*(1 - 3*P)**2))
    return {k: int(v) for k, v in (F**((p - 1)//2)).to_dict().items()}


def gamma(table, p, r, h):
    """The operator Gamma_r applied to h."""
    return [sum(table.get((p*a + p - 1 - i, p*b + r - j), 0)*c
                for c, (i, j) in zip(h, MONOMIALS) if c) % p
            for a, b in MONOMIALS]


def certify(p):
    """An m as described above, or None."""
    table = power_of_F(p)
    e = [2, -7 % p, 3, 0, 0, 0]
    omega = [1, -5 % p, 3, -1 % p, 0, 10 % p]
    tenth = pow(10, -1, p)

    def V0(h):                          # V_0(1, P, P^2, P^3) = -(7, 9, 3, 1)/10
        return -(7*h[0] + 9*h[1] + 3*h[2] + h[3])*tenth % p

    high = range((p + 1)//2, p)
    # Consistency check: high digits map e and Omega to multiples of e.
    for s in high:
        for h in (e, omega):
            g = gamma(table, p, s, h)
            if any((x - g[2]*pow(3, -1, p)*y) % p for x, y in zip(g, e)):
                raise ArithmeticError('p = %d: a high digit leaves the line of e' % p)
    for s in high:
        if V0(gamma(table, p, s, e)) == 0:
            return s
    images = [gamma(table, p, d, e) for d in range(p)]
    for s in high:
        for d in range(p):
            if V0(gamma(table, p, s, images[d])) == 0:
                return d + s*p
    return None


def main(lo, hi):
    failed = []
    print('# p  m  case')
    for p in range(max(lo, 7), hi):
        if any(p % q == 0 for q in range(2, p)):
            continue
        m = certify(p)
        if m is None:
            failed.append(p)
            continue
        print(p, m, 'a' if any(w % p == 0 for w in W_list(p - 1)) else 'b', flush=True)
    if failed:
        sys.exit('no certificate found for p = %s' % failed)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(int(sys.argv[1]), int(sys.argv[2]))
