#!/usr/bin/env python3
"""
Creative telescoping by plain linear algebra (no ore_algebra, no Sage).

We want a differential operator L = sum_k q_k(x) d^k/dx^k and Laurent polynomials A, B with

    L( N0/Q ) = z d/dz ( A / Q^r ) + w d/dw ( B / Q^r )          (*)

Here Q(x,z,w) is a Laurent polynomial. Constant-term extraction kills the right-hand side, so
(*) gives L F = 0 for F(x) = CT_{z,w}[ N0/Q ].  Clearing denominators, (*) is the POLYNOMIAL identity

    sum_k q_k * P_k * Q^(r-k) = Q*(zA_z + wB_w) - r*(A*zQ_z + B*wQ_w),
    P_0 = N0,  P_{k+1} = dP_k/dx * Q - (k+1) * P_k * Q_x.

The script finds (q, A, B) mod primes, lifts them to rationals (CRT + rational reconstruction),
and then CHECKS (*) EXACTLY over the integers. The exact check is the proof.

Needs:  pip install python-flint sympy
Usage:
  python3 telescope.py W                      # self-test (should take seconds)
  python3 telescope.py T r dq N da            # real problem: ODE order r, deg_x of q_k = dq,
                                              # A,B supported on |i|,|j| <= N, x-degree <= da
  python3 telescope.py T r dq N da --size     # only print the size of the linear system
"""
import sys, time, itertools
from fractions import Fraction
from math import gcd, isqrt
from flint import nmod_mat

# ---------- sparse Laurent polynomials in (z,w) and polynomials in x: dict {(i,j,e): coeff} ----------
def padd(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + c * v
        if r[k] == 0: del r[k]
    return r
def pmul(a, b):
    r = {}
    for (i, j, e), u in a.items():
        for (k, l, f), v in b.items():
            m = (i + k, j + l, e + f); r[m] = r.get(m, 0) + u * v
    return {k: v for k, v in r.items() if v}
def dz(a): return {k: v * k[0] for k, v in a.items() if k[0]}          # z d/dz
def dw(a): return {k: v * k[1] for k, v in a.items() if k[1]}          # w d/dw
def dx(a): return {(i, j, e - 1): v * e for (i, j, e), v in a.items() if e}
def mono(i, j, e, c=1): return {(i, j, e): c}
def sc(a, c): return {k: v * c for k, v in a.items()}

# ---------- the two problems ----------
def problem_W():
    """W(n) = CT (u^2+v^2-uv)^n, u=z+1/z, v=w+1/w.  F(x) = CT 1/(1-xF) = sum W(n) x^n."""
    u = {(1,0,0):1,(-1,0,0):1}; v = {(0,1,0):1,(0,-1,0):1}
    Fz = padd(padd(pmul(u,u), pmul(v,v)), pmul(u,v), -1)
    Q = padd(mono(0,0,0), pmul(mono(0,0,1), Fz), -1)
    return Q, mono(0,0,0), "W"

def problem_T():
    """T(n) = CT tr(M^(2n)), M the 3x3 walk matrix.  Q = det(I - xM) (tridiagonal 3x3):
       Q = (1-x*al)(1-x*be) - x^2 (2-z^2-z^-2)(1-x*al) - x^2 (2-w^2-w^-2)(1-x*be)
       F(x) = CT[-Q_x/Q] = sum_{m>=1} tr-average(M^m) x^(m-1)."""
    al = {(1,0,0):1,(-1,0,0):1}; be = {(0,1,0):1,(0,-1,0):1}
    one = mono(0,0,0); X = mono(0,0,1)
    s2z = {(0,0,0):2,(2,0,0):-1,(-2,0,0):-1}; s2w = {(0,0,0):2,(0,2,0):-1,(0,-2,0):-1}
    oa = padd(one, pmul(X, al), -1); ob = padd(one, pmul(X, be), -1)
    X2 = mono(0,0,2)
    Q = padd(pmul(oa, ob), pmul(pmul(X2, s2z), oa), -1)
    Q = padd(Q, pmul(pmul(X2, s2w), ob), -1)
    return Q, sc(dx(Q), -1), "T"

# ---------- build the linear system ----------
SYM = True

def build(Q, N0, r, dq, N, da):
    Qx, Qz, Qw = dx(Q), dz(Q), dw(Q)
    P = [N0]
    for k in range(r): P.append(padd(pmul(dx(P[k]), Q), pmul(P[k], Qx), -(k + 1)))
    Qp = [mono(0,0,0)]
    for _ in range(r): Qp.append(pmul(Qp[-1], Q))
    S = [pmul(P[k], Qp[r - k]) for k in range(r + 1)]
    cols = []   # (label, image polynomial)
    for k in range(r + 1):
        for e in range(dq + 1): cols.append((('q', k, e), {(i, j, f + e): v for (i, j, f), v in S[k].items()}, None, None))
    if SYM:
        # Q is invariant under z->1/z, w->1/w, z<->w. Averaging a certificate over this group of 8 gives one with
        #   A odd in z, even in w,  B(z,w) = A(w,z).   Basis: (z^i - z^-i)(w^j + w^-j), i=1..N, j=0..N (j=0 uses 1).
        for i in range(1, N + 1):
            for j in range(0, N + 1):
                for e in range(da + 1):
                    A = {(i, 0, e): 1, (-i, 0, e): -1}
                    wj = {(0, j, 0): 1, (0, -j, 0): 1} if j else {(0, 0, 0): 1}
                    A = pmul(A, wj); B = {(b, a, f): v for (a, b, f), v in A.items()}
                    img = padd(pmul(Q, padd(dz(A), dw(B))), padd(pmul(A, Qz), pmul(B, Qw)), -r)
                    cols.append((('S', i, j, e), img, A, B))
        return cols
    QzA = {}  # images of A-monomials: x^e z^i w^j -> i*Q - r*zQ_z  (times monomial)
    for i in range(-N, N + 1):
        for j in range(-N, N + 1):
            for e in range(da + 1):
                m = mono(i, j, e)
                cols.append((('A', i, j, e), pmul(m, padd(sc(Q, i), Qz, -r)), None, None))
                cols.append((('B', i, j, e), pmul(m, padd(sc(Q, j), Qw, -r)), None, None))
    return cols

def rowmap(cols):
    rows = {}
    for _, img, *_x in cols:
        for key in img:
            if SYM and not (key[0] >= key[1] >= 0): continue
            rows.setdefault(key, len(rows))
    return rows

def stage1(cols, rows, p):
    """Operator part: nullspace of the full system, projected to the q-unknowns (must be 1-dimensional)."""
    nr, nc = len(rows), len(cols)
    ent = [0] * (nr * nc)
    for c, (_, img, *_x) in enumerate(cols):
        for key, v in img.items():
            if key in rows: ent[rows[key] * nc + c] = v % p
    X, nul = nmod_mat(nr, nc, ent, p).nullspace()
    qi = [i for i, (l, *_x) in enumerate(cols) if l[0] == 'q']
    sub = nmod_mat(len(qi), nul, [int(X[i, c]) for i in qi for c in range(nul)], p)
    if sub.rank() != 1: return None, (nul, sub.rank())
    c = next(c for c in range(nul) if any(int(sub[i, c]) for i in range(len(qi))))
    v = [int(sub[i, c]) for i in range(len(qi))]
    inv = pow(next(x for x in v if x), -1, p)
    return [x * inv % p for x in v], nul

def stage2(cols, rows, qvals, p):
    """With q fixed, find A,B: solve (A,B part) y = -(q part); free variables set to 0. Returns (pivots, y)."""
    qi = [i for i, (l, *_x) in enumerate(cols) if l[0] == 'q']; ab = [i for i, (l, *_x) in enumerate(cols) if l[0] != 'q']
    nr, nab = len(rows), len(ab)
    ent = [0] * (nr * (nab + 1))
    for c, i in enumerate(ab):
        for key, v in cols[i][1].items():
            if key in rows: ent[rows[key] * (nab + 1) + c] = v % p
    for qv, i in zip(qvals, qi):
        for key, v in cols[i][1].items():
            if key in rows: ent[rows[key] * (nab + 1) + nab] = (ent[rows[key] * (nab + 1) + nab] + qv * v) % p
    R, rk = nmod_mat(nr, nab + 1, ent, p).rref()
    piv, y = [], [0] * nab
    for r_ in range(rk):
        c = next(c for c in range(nab + 1) if int(R[r_, c]))
        if c == nab: return None, None          # inconsistent: no certificate with these bounds
        piv.append(c); y[c] = int(R[r_, nab])
    return piv, y

def crt_add(res, mod, v, p):
    if res is None: return v, p
    i2 = pow(mod, -1, p); return [a + mod * ((b - a) * i2 % p) for a, b in zip(res, v)], mod * p

def lift(cols, primes):
    rows = rowmap(cols); qi = [i for i, (l, *_x) in enumerate(cols) if l[0] == 'q']
    ab = [i for i, (l, *_x) in enumerate(cols) if l[0] != 'q']
    # --- q ---
    res, mod, prev, q = None, 1, None, None
    for t, p in enumerate(primes):
        v, nul = stage1(cols, rows, p)
        if v is None: print(f"  stage 1 at prime {p}: (nullity, rank of operator part) = {nul}; need rank 1"); return None
        res, mod = crt_add(res, mod, v, p)
        if t % 2 == 1:
            rat = [ratrec(x, mod) for x in res]
            if None not in rat and rat == prev: q = rat; break
            prev = rat
    if q is None: print("  stage 1: reconstruction did not stabilise"); return None
    print("  operator found:", sum(1 for c in q if c), "nonzero coefficients")
    # --- A,B ---
    res, mod, prev, piv0 = None, 1, None, None
    for t, p in enumerate(primes):
        qm = [c.numerator * pow(c.denominator, -1, p) % p for c in q]
        piv, y = stage2(cols, rows, qm, p)
        if piv is None: print("  stage 2: no certificate with these (N, da)"); return None
        if piv0 is None: piv0 = piv
        if piv != piv0: continue
        res, mod = crt_add(res, mod, y, p)
        if t % 2 == 1:
            rat = [ratrec(x, mod) for x in res]
            if None not in rat and rat == prev:
                full = [Fraction(0)] * len(cols)
                for i, c in zip(qi, q): full[i] = c
                for i, c in zip(ab, rat): full[i] = c
                return full
            prev = rat
    return None

def ratrec(x, m):
    B = isqrt(m // 2); a, b, u, w = m, x % m, 0, 1
    while b > B: k = a // b; a, b, u, w = b, a - k * b, w, u - k * w
    if w == 0 or abs(w) > B: return None
    return Fraction(b, w) if w > 0 else Fraction(-b, -w)

def verify_exact(cols, sol, Q, N0, r):
    """Exact check of the polynomial identity over Z (after clearing denominators)."""
    den = 1
    for c in sol: den = den * c.denominator // gcd(den, c.denominator)
    tot = {}
    for (lab, img, *_x), c in zip(cols, sol):
        if c == 0: continue
        w = int(c * den)
        sgn = 1 if lab[0] == 'q' else -1   # (sum q S) - (A part + B part) = 0
        for key, v in img.items():
            tot[key] = tot.get(key, 0) + sgn * w * v
    return all(v == 0 for v in tot.values())

def operator(cols, sol):
    q = {}
    for (lab, *_x), c in zip(cols, sol):
        if lab[0] == 'q' and c: q.setdefault(lab[1], {})[lab[2]] = c
    return q   # {k: {e: coeff}}  meaning sum_k sum_e coeff x^e d^k

def check_series(q, f, K):
    """Apply L to the power series f (list of Fractions) and report the first nonzero coefficient."""
    out = [Fraction(0)] * K
    for k, poly in q.items():
        for e, c in poly.items():
            for m in range(K):       # coefficient of x^m in x^e d^k F  needs f[m-e+k]
                s = m - e + k
                if s - k < 0 or s >= len(f): continue
                ff = 1
                for t in range(k): ff *= (s - t)
                out[m] += c * ff * f[s]
    return next((m for m, v in enumerate(out) if v), None)

def primes_from(start, n):
    from sympy import prevprime
    out, q = [], start
    while len(out) < n: q = prevprime(q); out.append(q)
    return out

if __name__ == "__main__":
    which = sys.argv[1]
    if "--nosym" in sys.argv: SYM = False
    if which == "W": Q, N0, name = problem_W(); r, dq, N, da = 2, 6, 4, 6
    else:
        Q, N0, name = problem_T(); r, dq, N, da = map(int, sys.argv[2:6])
    t0 = time.time()
    if "--search" in sys.argv or which == "W":
        P1 = primes_from(2**61, 1)[0]
        for dq in range(0, 60):
            da = dq + 3 if which == "W" else da
            cols = build(Q, N0, r, dq, N, da); rows = rowmap(cols)
            v, info = stage1(cols, rows, P1)
            print(f"  dq={dq}: unknowns={len(cols)} equations={len(rows)} -> {'unique operator' if v else info}", flush=True)
            if v or (isinstance(info, tuple) and info[1] > 1): break
    cols = build(Q, N0, r, dq, N, da); rows = rowmap(cols)
    print(f"{name}: order r={r}, dq={dq}, unknowns={len(cols)}, equations={len(rows)}")
    if "--size" in sys.argv: sys.exit()
    sol = lift(cols, primes_from(2**62, 40))
    if sol is None: print("no certificate found with these parameters"); sys.exit(1)
    ok = verify_exact(cols, sol, Q, N0, r)
    print("EXACT CERTIFICATE VERIFIED over Z:", ok, f"({time.time()-t0:.1f}s)")
    print("operator  sum_k sum_e c * x^e d^k :", operator(cols, sol))
    if name == "W":
        from math import comb
        B = lambda m: comb(2*m, m)
        Wn = [Fraction(sum(comb(n,2*m)*comb(n-2*m,j)*B(m+j)*B(n-m-j) for m in range(n//2+1) for j in range(n-2*m+1))) for n in range(60)]
        print("series check (None = L annihilates 60 terms):", check_series(operator(cols, sol), Wn, 50))
