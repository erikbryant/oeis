# combine_recurrences.sage
#
# Combine the recurrences for B(n)^2, W(n) and T(n) into one for
#     a(n) = (B(n)^2 + 2 W(n) + 3 T(n)) / 12
# by taking their least common left multiple.
#
#   sage combine_recurrences.sage
#
# Needs SageMath with the ore_algebra package
# (https://github.com/mkauers/ore_algebra), and recurrence_T.txt in the
# current folder.  Writes recurrence_a_combined.txt, in the same format as
# recurrence_T.txt: line i+1 lists the coefficients of p_i(n), constant term
# first, where sum_i p_i(n) a(n+i) = 0.
#
# The recurrences for B(n)^2 and W(n) are proven.  The one for T(n) is a
# conjecture, so the result is conditional on it.

import numpy as np
from ore_algebra import OreAlgebra

N = 150                    # check against a(0), ..., a(N)

R = PolynomialRing(ZZ, 'n')
n = R.gen()
A = OreAlgebra(R, 'Sn')    # Sn is the shift: Sn f(n) = f(n+1)
Sn = A.gen()


def read_recurrence(name):
    with open(name) as f:
        return A([R([ZZ(c) for c in line.split()]) for line in f if line.strip()])


def direct_counts(N):
    """a(0..N) by counting die walks exactly; uses no formula or recurrence.

    A closed 2m-step walk splits into two m-step halves with the same end
    position and orientation, so a(m) is a sum of squares."""
    RN = matrix(ZZ, [[1, 0, 0], [0, 0, 1], [0, -1, 0]])
    RE = matrix(ZZ, [[0, 0, 1], [0, 1, 0], [-1, 0, 0]])
    rolls = [(RE, 1, 1), (RE**(-1), 0, 0), (RN, 1, 0), (RN**(-1), 0, 1)]
    key = lambda M: tuple(M.list())
    G = [identity_matrix(ZZ, 3)]
    index = {key(G[0]): 0}
    for g in G:
        for M, _, _ in rolls:
            h = M*g
            if key(h) not in index:
                index[key(h)] = len(G)
                G.append(h)
    assert len(G) == 24
    # x+y and x-y each change by +-1 at every step, so index by those.
    cur = {int(0): np.array([[int(1)]], dtype=object)}
    out = []
    for m in range(N + 1):
        out.append(ZZ(sum(int((c*c).sum()) for c in cur.values())))
        k = int(m + 1)
        new = {}
        for g, c in cur.items():
            for M, du, dv in rolls:
                h = index[key(M*G[g])]
                if h not in new:
                    new[h] = np.zeros((k + 1, k + 1), dtype=object)
                new[h][int(du):int(du) + k, int(dv):int(dv) + k] += c
        cur = new
    return out


def failures(L, seq):
    """Number of windows of seq on which L does not vanish, and the total."""
    p = L.list()
    r = len(p) - 1
    bad = sum(1 for m in range(len(seq) - r)
              if sum(p[i](m)*seq[m + i] for i in range(r + 1)) != 0)
    return bad, len(seq) - r


L_B = (n + 1)**2*Sn - 4*(2*n + 1)**2
L_W = ((n + 2)*(n + 3)**2*Sn**3
       - (n + 2)*(19*n**2 + 95*n + 118)*Sn**2
       + 24*(4*n**3 + 24*n**2 + 46*n + 29)*Sn
       - 144*(n + 1)**2*(n + 3))
L_T = read_recurrence('recurrence_T.txt')

print('orders of the three recurrences:', L_B.order(), L_W.order(), L_T.order())
L = L_B.lclm(L_W).lclm(L_T)

# Clear denominators and common factors of the coefficients.
co = L.list()
den = lcm([c.denominator() for c in co])
co = [R(c*den) for c in co]
g = gcd(co)
co = [c // g for c in co]
L = A(co)

for name, factor in (('B^2', L_B), ('W', L_W), ('T', L_T)):
    K = L.change_ring(R.fraction_field())
    rem = K % factor.change_ring(R.fraction_field())
    assert rem == 0, 'not a left multiple of the recurrence for ' + name

print('combined recurrence: order %d, degree %d'
      % (L.order(), max(c.degree() for c in co)))

seq = direct_counts(N)
assert seq[:9] == [1, 4, 28, 232, 2108, 20464, 210432, 2286960, 26242524]
bad, total = failures(L, seq)
print('checked on a(0..%d), counted directly: %d windows, %d failures'
      % (N, total, bad))
assert bad == 0

with open('recurrence_a_combined.txt', 'w') as f:
    for c in co:
        f.write(' '.join(str(x) for x in c.list()) + '\n')
print('wrote recurrence_a_combined.txt')
