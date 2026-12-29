#!/usr/bin/env python3
"""Find the recurrences for T(n) and a(n) numerically, and check them.

  python3 fit_recurrences.py tables   minimal-degree tables, modulo 10^9+7
  python3 fit_recurrences.py probe    lower bounds on operator order and degree
  python3 fit_recurrences.py T        order 9, degree 15 recurrence for T(n)
  python3 fit_recurrences.py a        order 14, degree 27 recurrence for a(n)

"T" and "a" fit modulo many primes, reconstruct integer coefficients, write
them to recurrence_T.txt / recurrence_a.txt, test them exactly for n <= 500 and
test them modulo 10^9+7 for n <= 600 against a direct count of die walks.
Output format: line i holds the coefficients of p_i(n), constant term first,
where sum_i p_i(n) * s(n+i) = 0.

This is how the recurrences were found.  The proofs are in the paper and in
prove_recurrences.sage.  An empty kernel here does prove that no recurrence or
equation of that shape exists.  Requires numpy.
"""
import os
import sys
from math import comb, gcd, isqrt
from multiprocessing import Pool
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CHECK_P = 10**9 + 7
NROOT = 1024            # torus grid; exact for n <= 511, since 2n < NROOT


def is_prime(n):
    if n % 2 == 0:
        return n == 2
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for b in (2, 3, 5, 7):          # deterministic below 3.2e9
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes(count):
    """Primes p = 1 mod NROOT just below 2^31."""
    out, p = [], (2**31 - 2) // NROOT * NROOT + 1
    while len(out) < count:
        if is_prime(p):
            out.append(p)
        p -= NROOT
    return out


def B2(n):
    return comb(2 * n, n)**2


def W_terms(N):
    return [sum(comb(2*m, m)**2 * comb(m, n - m) * (-3)**(n - m)
                for m in range((n + 1)//2, n + 1)) for n in range(N + 1)]


def T_mod(N, p):
    """T(0..N) mod p from the cubic, averaging over NROOT-th roots of unity."""
    assert 2 * N < NROOT and p % NROOT == 1
    g = 2
    while pow(g, (p - 1)//2, p) == 1:
        g += 1
    r = pow(g, (p - 1)//NROOT, p)
    h = NROOT // 2
    inv2 = (p + 1)//2
    c = np.array([(pow(r, k, p) + pow(r, NROOT - k, p)) * inv2 % p
                  for k in range(h + 1)], dtype=np.int64)
    m = np.full(h + 1, 2, dtype=np.int64); m[0] = m[h] = 1
    i, j = np.triu_indices(h + 1)
    wt = m[i] * m[j] * np.where(i == j, 1, 2)
    x, y = c[i], c[j]
    x2, y2, xy = x*x % p, y*y % p, x*y % p
    s = (x2 + y2) % p
    E1 = 4*(4 - s) % p
    E2 = 16*((4 - 2*s - s*s % p + 5*(xy*xy % p)) % p) % p
    u = (s - xy - 1) % p
    E3 = 64*(((x + y) % p)**2 % p * (u*u % p) % p) % p
    p0 = np.full_like(x, 3)
    p1 = E1
    p2 = (E1*E1 % p - 2*E2) % p
    ninv = pow(NROOT*NROOT, -1, p)
    out = []
    for _ in range(N + 1):
        out.append(int((p0*wt % p).sum()) % p * ninv % p)
        p0, p1, p2 = p1, p2, (E1*p2 % p - E2*p1 % p + E3*p0 % p) % p
    return out


def die_counts(N, p):
    """Direct count modulo p: returns lists a(0..N), T(0..N).

    Dynamic programming over (position, orientation).  A closed 2n-step walk is
    split into two n-step halves.  Axis signs are followed through the 24
    rotation matrices, so neither the cubic nor the theorem is used."""
    R = {'N': ((1,0,0),(0,0,1),(0,-1,0)), 'E': ((0,0,1),(0,1,0),(-1,0,0))}
    tr = lambda M: tuple(zip(*M))
    R['S'], R['W'] = tr(R['N']), tr(R['E'])
    mul = lambda A, B: tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))
                                   for j in range(3)) for i in range(3))
    I = ((1,0,0),(0,1,0),(0,0,1))
    G, idx = [I], {I: 0}
    for g in G:
        for s in 'NESW':
            h = mul(R[s], g)
            if h not in idx:
                idx[h] = len(G); G.append(h)
    assert len(G) == 24
    # In coordinates u=x+y, v=x-y every step changes both u and v by +-1.
    # Index (u+n)/2, (v+n)/2 at time n.
    shift = {'E': (1, 1), 'W': (0, 0), 'N': (1, 0), 'S': (0, 1)}
    left = {s: [idx[mul(R[s], g)] for g in G] for s in 'NESW'}
    Garr = np.array(G, dtype=np.int64)
    cur = np.zeros((24, 1, 1), dtype=np.int64); cur[0] = 1
    aa, tt = [], []
    for n in range(N + 1):
        # first half ends at (pos,g); the second half, inverted, is an n-step
        # walk to the same pos with rotation h; net rotation is h^-1 g.
        aa.append(int((cur*cur % p).sum()) % p)
        t = 0
        for i in range(3):
            for j in range(3):
                m = np.zeros(cur.shape[1:], dtype=np.int64)
                for k in range(24):
                    if Garr[k, i, j]:
                        m += Garr[k, i, j]*cur[k]
                m %= p
                t += int((m*m % p).sum())
        tt.append(t % p)
        if n < N:
            new = np.zeros((24, n + 2, n + 2), dtype=np.int64)
            for s, (du, dv) in shift.items():
                for k in range(24):
                    if (k_nonzero := cur[k]).any():
                        new[left[s][k], du:du+n+1, dv:dv+n+1] += k_nonzero
            cur = new % p
    return aa, tt


def nullspace(M, p):
    """Row-reduce M mod p; return (rank, basis vectors of the right kernel)."""
    M = M % p
    rows, cols = M.shape
    piv, r = [], 0
    for c in range(cols):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        M[r, c:] = M[r, c:] * pow(int(M[r, c]), -1, p) % p
        f = M[:, c].copy(); f[r] = 0
        t = np.nonzero(f)[0]
        M[t, c:] = (M[t, c:] - f[t, None]*M[r, c:] % p) % p
        piv.append(c); r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in set(piv)]
    basis = []
    for c in free:
        v = [0]*cols; v[c] = 1
        for i, q in enumerate(piv):
            v[q] = int(-M[i, c]) % p
        basis.append(v)
    return len(piv), basis


def system(seq, r, d, p):
    n = np.arange(len(seq) - r, dtype=np.int64)
    s = np.array(seq, dtype=np.int64)
    cols = []
    for i in range(r + 1):
        v = s[i:i + len(n)] % p
        for _ in range(d + 1):
            cols.append(v); v = v*n % p
    return np.stack(cols, axis=1)


def fit(args):
    kind, N, r, d, p = args
    t = T_mod(N, p)
    if kind == 'a':
        inv = pow(12, -1, p)
        w = W_terms(N)
        t = [(B2(n) + 2*w[n] + 3*t[n]) * inv % p for n in range(N + 1)]
    _, ker = nullspace(system(t, r, d, p), p)
    # The kernel has dimension 2 for T and 3 for a.  Take the echelon basis
    # vector with the earliest free column; this choice is the same mod every p.
    assert len(ker) == (3 if kind == 'a' else 2), (p, len(ker))
    v = ker[0]
    return p, v, max(i for i, x in enumerate(v) if x)


def crt_vectors(res):
    mod, vec = 1, None
    for p, v in res:
        if vec is None:
            mod, vec = p, v[:]
            continue
        inv = pow(mod, -1, p)
        vec = [x + mod*((y - x)*inv % p) for x, y in zip(vec, v)]
        mod *= p
    return mod, vec


def ratrec(x, m):
    b = isqrt(m//2)
    r0, r1, s0, s1 = m, x, 0, 1
    while r1 > b:
        q = r0//r1
        r0, r1, s0, s1 = r1, r0 - q*r1, s1, s0 - q*s1
    if s1 == 0 or abs(s1) > b:
        raise ValueError('need more primes')
    return (r1, s1) if s1 > 0 else (-r1, -s1)


def exact_T(N, pool):
    ps = primes((4*N + 2)//30 + 2)            # 0 <= T(n) <= 3*16^n
    vals = pool.starmap(T_mod, [(N, p) for p in ps])
    return crt_vectors(list(zip(ps, vals)))[1]


def residuals(seq, P, p=None):
    r = len(P) - 1
    bad = 0
    for n in range(len(seq) - r):
        t = 0
        for i, q in enumerate(P):
            v = 0
            for c in reversed(q):
                v = v*n + c
                if p: v %= p
            t += v*seq[n + i]
        bad += (t % p if p else t) != 0
    return len(seq) - r, bad


def reconstruct(kind):
    r, d, N, k = (9, 15, 180, 68) if kind == 'T' else (14, 27, 445, 336)
    print(f'{kind}: order {r}, degree {d}: {(r+1)*(d+1)} unknowns, '
          f'{N + 1 - r} equations, {k} primes', flush=True)
    with Pool() as pool:
        res = pool.map(fit, [(kind, N, r, d, p) for p in primes(k)])
        assert len({x[2] for x in res}) == 1      # same free column every time
        mod, vec = crt_vectors([x[:2] for x in res])
        fr = [ratrec(x, mod) for x in vec]
        T = exact_T(500, pool)
    den = 1
    for _, b in fr:
        den = den*b//gcd(den, b)
    co = [a*(den//b) for a, b in fr]
    g = 0
    for c in co:
        g = gcd(g, c)
    co = [c//g for c in co]
    P = [co[i*(d + 1):(i + 1)*(d + 1)] for i in range(r + 1)]
    print('largest coefficient has', max(len(str(abs(c))) for c in co), 'digits')
    with open(os.path.join(HERE, f'recurrence_{kind}.txt'), 'w') as f:
        for q in P:
            f.write(' '.join(map(str, q)) + '\n')
    seq = T
    if kind == 'a':
        w = W_terms(500)
        tot = [B2(n) + 2*w[n] + 3*T[n] for n in range(501)]
        assert all(x % 12 == 0 for x in tot)
        seq = [x//12 for x in tot]
    exact = residuals(seq, P)
    print('exact, n<=500: %d windows, %d failures' % exact, flush=True)
    assert CHECK_P not in primes(k)
    a, t = die_counts(600, CHECK_P)
    direct = residuals(t if kind == 'T' else a, P, CHECK_P)
    print('direct count mod 10^9+7, n<=600: %d windows, %d failures' % direct)
    if exact[1] or direct[1]:
        sys.exit('the recurrence failed a check')


def tables():
    p = CHECK_P
    a, t = die_counts(600, p)
    for name, seq, orders in (('T', t, (7,8,9,10,11,12,13,15,17,20,24)),
                              ('a', a, (12,13,14,15,16,18))):
        for r in orders:
            for d in range(1, 100):
                unk, eq = (r+1)*(d+1), len(seq) - r
                if eq < unk + 15:
                    print(name, 'order', r, ': none found'); break
                # a quick test on few equations first, then on all of them
                M = system(seq, r, d, p)
                if nullspace(M[:unk + 15].copy(), p)[0] < unk:
                    rk = nullspace(M, p)[0]
                    if rk < unk:
                        print(name, 'order', r, 'min degree', d, 'unknowns', unk,
                              'equations', eq, 'kernel', unk - rk, flush=True)
                        break


def probe():
    """Which recurrences for T, and equations for H = sum t_m x^(m-1), can exist?"""
    p = primes(1)[0]
    t = T_mod(500, p)
    ker = lambda M: M.shape[1] - nullspace(M, p)[0]
    for r, d in ((53, 7), (28, 8), (29, 8)):
        print(f'T: order {r}, degree {d}: kernel {ker(system(t, r, d, p))}', flush=True)
    h = [0]*1001                        # h[j] = t_{j+1}
    for n in range(1, 501):
        h[2*n - 1] = t[n]

    def ode(r, d):                      # sum_{k<=r} q_k(x) H^(k), deg q_k <= d
        E, cols = len(h) - r, []
        for k in range(r + 1):
            der = []
            for j in range(E):
                v = h[j + k]
                for i in range(k):
                    v = v*(j + k - i) % p
                der.append(v)
            cols += [[0]*e + der[:E - e] for e in range(d + 1)]
        return np.array(cols, dtype=np.int64).T

    for r, d in ((8, 30), (8, 90), (9, 70), (9, 71), (10, 45), (10, 46),
                 (11, 36), (11, 37), (12, 32), (12, 33)):
        M = ode(r, d)
        print(f'H: order {r}, x-degree {d}: {M.shape[1]} unknowns, '
              f'{M.shape[0]} equations, kernel {ker(M)}', flush=True)


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) == 2 else ''
    if cmd == 'tables': tables()
    elif cmd == 'probe': probe()
    elif cmd in ('T', 'a'): reconstruct(cmd)
    else: sys.exit(__doc__)
