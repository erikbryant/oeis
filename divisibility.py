#!/usr/bin/env python3
"""Divisibility of a(n) by primes p, for almost all n (the density theorem, Appendix A).

  python3 divisibility.py [PMAX]   check every prime 5 <= p < PMAX (default 170)
  python3 divisibility.py test     check the digit method against exact T(n)

For each prime p this computes the space spanned by the polynomials reachable
from 3D - x D_x under the operators Lambda_d of the paper, finds a word in the
digits whose product of operators is 0 on that space, and then checks the word
directly on a basis.  It also lists the r < p with p | W(r).

Needs a C compiler: E^(p-1) mod p is computed by the helper dpow.c, which is
compiled on first use.  Uses compute.py.  The prime 167 takes about 2 minutes
and 2 GB of memory.
"""
import os
import subprocess
import sys

from compute import START, D, W_list, T_list

HERE = os.path.dirname(os.path.abspath(__file__))
DPOW = os.path.join(HERE, 'dpow')


def power_table(p):
    """Coefficients of D^(p-1) mod p near multiples of p, as a dict."""
    src = os.path.join(HERE, 'dpow.c')
    if not os.path.exists(DPOW) or os.path.getmtime(DPOW) < os.path.getmtime(src):
        subprocess.run(['cc', '-O3', '-o', DPOW, src], check=True)
    inp = '%d\n' % len(D) + ''.join('%d %d %d %d\n' % (k + (v,)) for k, v in D.items())
    out = subprocess.run([DPOW, str(p)], input=inp, capture_output=True,
                         text=True, check=True).stdout
    table = {}
    for line in out.split('\n'):
        if line:
            i, j, k, v = map(int, line.split())
            table[i, j, k] = v
    return table


def step(table, p, R, d):
    """Lambda_d: the part of R*D^(p-1) with exponents (p*a + d, p*b, p*e), divided out."""
    out = {}
    for a in range(4):
        for b in range(-4, 5):
            for e in range(-4, 5):
                s = 0
                for (i, j, k), v in R.items():
                    w = table.get((p*a + d - i, p*b - j, p*e - k))
                    if w:
                        s += v*w
                if s % p:
                    out[a, b, e] = s % p
    return out


def reachable(table, p):
    """Reduced echelon basis of the span of everything reachable from START."""
    basis = []                                  # list of (pivot, vector)

    def add(R):
        R = dict(R)
        for key, B in basis:
            c = R.get(key, 0)
            if c:
                R = {k: (R.get(k, 0) - c*B.get(k, 0)) % p for k in set(R) | set(B)}
                R = {k: v for k, v in R.items() if v}
        if not R:
            return
        key = min(R)
        inv = pow(R[key], -1, p)
        R = {k: v*inv % p for k, v in R.items()}
        for n, (k2, B) in enumerate(basis):
            c = B.get(key, 0)
            if c:
                B = {k: (B.get(k, 0) - c*R.get(k, 0)) % p for k in set(B) | set(R)}
                basis[n] = (k2, {k: v for k, v in B.items() if v})
        basis.append((key, R))

    add({k: v % p for k, v in START.items() if v % p})
    i = 0
    while i < len(basis):
        for d in range(p):
            add(step(table, p, basis[i][1], d))
        i += 1
    return basis


def killing_word(table, p, basis):
    """A word (digits applied first to last) whose operator product is 0 on the span."""
    keys = [k for k, _ in basis]
    n = len(keys)
    mats = [[[step(table, p, B, d).get(k, 0) for k in keys] for _, B in basis]
            for d in range(p)]

    def rref(rows):
        rows, out = [list(r) for r in rows], []
        for col in range(n):
            piv = next((r for r in rows if r[col]), None)
            if piv is None:
                continue
            rows.remove(piv)
            inv = pow(piv[col], -1, p)
            piv = [x*inv % p for x in piv]
            rows = [[(x - r[col]*y) % p for x, y in zip(r, piv)] for r in rows]
            out = [[(x - o[col]*y) % p for x, y in zip(o, piv)] for o in out]
            out.append(piv)
        return tuple(map(tuple, out))

    def image(sub, d):
        M = mats[d]
        return rref([[sum(r[i]*M[i][j] for i in range(n)) % p for j in range(n)]
                     for r in sub])

    # Beam search over images of the whole span, smallest dimension first.
    level = {rref([[int(i == j) for j in range(n)] for i in range(n)]): []}
    seen = set(level)
    for _ in range(12):
        nxt = {}
        for sub, word in level.items():
            for d in range(p):
                t = image(sub, d)
                if not t:
                    return word + [d]
                if t not in seen:
                    seen.add(t)
                    nxt[t] = word + [d]
        level = dict(sorted(nxt.items(), key=lambda kv: len(kv[0]))[:3000])
    return None


def check(p):
    table = power_table(p)
    basis = reachable(table, p)
    word = killing_word(table, p, basis)
    ok = word is not None
    for _, B in basis if ok else ():
        for d in word:
            B = step(table, p, B, d)
        ok = ok and not B
    w = W_list(p - 1)
    zeros = [r for r in range(p) if w[r] % p == 0]
    case = '(a) p | a(n)' if zeros else '(b) p does not divide a(n)'
    print('p = %3d  dim %d  word %-16s %s  W(r) = 0 mod p for r in %-10s %s'
          % (p, len(basis), word, 'ok  ' if ok else 'FAIL', zeros, case), flush=True)
    return ok


def test():
    T = T_list(400)
    for p in (5, 7, 11, 13, 17):
        table = power_table(p)
        for n in range(401):
            R, N = {k: v % p for k, v in START.items() if v % p}, 2*n
            while N and R:
                N, d = divmod(N, p)
                R = step(table, p, R, d)
            assert R.get((0, 0, 0), 0) == T[n] % p, (p, n)
        print('ok  T(n) mod %d by digits, n = 0..400' % p, flush=True)


if __name__ == '__main__':
    os.chdir(HERE)
    if sys.argv[1:] == ['test']:
        test()
    else:
        pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 170
        primes = [q for q in range(5, pmax) if all(q % r for r in range(2, q))]
        if not all([check(q) for q in primes]):
            sys.exit('some prime failed')
