# prove_recurrences.sage
#
# Exact verification of the computer-assisted steps in the proof of the
# recurrences for T(n) and a(n).  Everything is done in exact arithmetic over
# QQ or ZZ; there are no modular or numerical steps.
#
#   sage prove_recurrences.sage
#
# Needs only SageMath.  Reads ode_T.txt (line i+1: coefficients of L_i(y),
# constant term first) and recurrence_T7.txt, recurrence_T.txt and
# recurrence_a.txt (line i+1: coefficients of p_i(n), constant term first,
# where sum_i p_i(n) s(n+i) = 0).  Stops with an error if any step fails.

def step(text, ok):
    print(('ok    ' if ok else 'FAIL  ') + text, flush=True)
    assert ok, text

# ---------------------------------------------------------------- Step 1
# The change of variables from the torus to the curve v^2 = F(P, y).
A.<a, b, x> = QQ[]                       # a = 2cos(theta), b = 2cos(phi)
y = x^2; P = x*(a + b)
D = (1 - x*a)*(1 - x*b) - y*(4 - a^2)*(1 - x*a) - y*(4 - b^2)*(1 - x*b)
om = 1 - 5*P + 10*y*P + 3*P^2 - P^3
N1 = ((1 - P)*(1 + P^2) - 4*y*(1 + 2*P))^2 - 4*P^2*y*(1 - 3*P)^2
N2 = (P - 2)*(P^2 - P + 2 - 16*y)
on_curve = lambda f: f in A.ideal(D)     # f = 0 wherever D = 0
step('x D_x (1-3P) = -2 Omega on D = 0', on_curve(x*D.derivative(x)*(1 - 3*P) + 2*om))
step('D_b - D_a = -(a-b) y (1-3P)', D.derivative(b) - D.derivative(a) == -(a - b)*y*(1 - 3*P))
step('N1 = y^2 (1-3P)^2 (a^2-4)(b^2-4) on D = 0',
     on_curve(N1 - y^2*(1 - 3*P)^2*(a^2 - 4)*(b^2 - 4)))
step('N2 = y (1-3P)(a-b)^2 on D = 0', on_curve(N2 - y*(1 - 3*P)*(a - b)^2))

# ---------------------------------------------------------------- Step 2
# The differential equation.  Forms A dP/v are reduced modulo exact forms to
# polynomials A of degree <= 8, using
#   d(P^k v)  = (k P^(k-1) F + P^k F'/2) dP/v,
#   b F'/v^3  = 2 b'/v - 2 (b/v)',      d/dy (A/v) = A_y/v - A F_y/(2 v^3).
Ky.<y> = QQ[]; K = Ky.fraction_field(); R.<P> = K[]
F = (1 - 3*P)*(P - 2)*(P^2 - P + 2 - 16*y)*(((1 - P)*(1 + P^2) - 4*y*(1 + 2*P))^2
                                            - 4*P^2*y*(1 - 3*P)^2)
om = 1 - 5*P + 10*y*P + 3*P^2 - P^3
dP = lambda f: f.derivative()
dy = lambda f: R([K(c).derivative() for c in f.list()])
g, _, t = xgcd(F, dP(F))
step('F has degree 10 and is squarefree', F.degree() == 10 and g == 1)

def reduce_form(f):
    while f.degree() >= 9:
        k = f.degree() - 9
        e = P^k*dP(F)/2 + (k*P^(k - 1)*F if k else 0)
        f -= f.leading_coefficient()/e.leading_coefficient()*e
    return f

def d_dy(f):
    B = -f*dy(F)/2
    c = (B*t) % F
    q = (B - c*dP(F))//F
    assert q*F + c*dP(F) == B
    return reduce_form(dy(f) + q + 2*dP(c))

G = [d_dy(P^i) for i in range(9)]
forms = [om]                             # theta^k applied to Omega, theta = y d/dy
for k in range(8):
    f = forms[-1]
    forms.append(y*(dy(f) + sum(f[i]*G[i] for i in range(9))))
M = matrix(K, [[f[j] for j in range(9)] for f in forms])
d = [lcm([c.denominator() for c in r]) for r in M.rows()]
ker = matrix(Ky, 9, 9, lambda i, j: Ky(M[i, j]*d[i])).left_kernel().basis_matrix()
step('Omega satisfies exactly one equation of order <= 8', ker.nrows() == 1)
L = [Ky(ker[0, i]*d[i]) for i in range(9)]
h = gcd(L); L = [c//h for c in L]
m = lcm([c.denominator() for p in L for c in p.list()])
h = gcd([ZZ(c*m) for p in L for c in p.list()])
L = [p*m/h for p in L]
step('order 8, coefficients of degree 29 in y',
     L[8] != 0 and max(p.degree() for p in L) == 29)
listed = [Ky([ZZ(c) for c in l.split()]) for l in open('ode_T.txt') if l.strip()]
step('the equation agrees with ode_T.txt', L == listed)
step('sum L_i theta^i Omega is exact', all(c == 0 for c in vector(K, L)*M))

# ---------------------------------------------------------------- Step 3
# Recurrences.
Zn.<n> = ZZ[]
read = lambda name: [Zn([ZZ(c) for c in l.split()]) for l in open(name) if l.strip()]
R29 = [Zn(sum(ZZ(L[i][29 - j])*(n + j)^i for i in range(9))) for j in range(30)]
R7, P9, P14 = (read('recurrence_%s.txt' % s) for s in ('T7', 'T', 'a'))
RB = [-4*(2*n + 1)^2, (n + 1)^2]
RW = [-144*(n + 1)^2*(n + 3), 24*(4*n^3 + 24*n^2 + 46*n + 29),
      -(n + 2)*(19*n^2 + 95*n + 118), (n + 2)*(n + 3)^2]
for name, S, r, dg in (('R7', R7, 7, 30), ('R9', P9, 9, 15), ('R14', P14, 14, 27)):
    step('%s has order %d and degree %d' % (name, r, dg),
         len(S) == r + 1 and max(p.degree() for p in S) == dg)
for name, S in (('R29', R29), ('R7', R7), ('B^2', RB), ('W', RW)):
    step('leading coefficient of %s has no root n = 0, 1, 2, ...' % name,
         all(r < 0 for r in S[-1].roots(ZZ, multiplicities=False)))


def implies(S, Q):
    """Every solution of the recurrence S also satisfies the recurrence Q.

    Fix n, take the r unit vectors as values at n, ..., n+r-1, and extend them
    by S.  Multiplied by the leading coefficients used, sum_i Q_i(n) s(n+i) is a
    polynomial in n of degree <= bound.  It vanishes at more than bound points,
    so it is zero."""
    r, q = len(S) - 1, len(Q) - 1
    bound = max(p.degree() for p in Q) + (q - r + 1)*max(p.degree() for p in S)
    for n0 in range(bound + 1):
        c = [[p(n0 + j) for p in S] for j in range(q - r + 1)]
        w = [p(n0) for p in Q]
        for e in range(r):
            s = [ZZ(i == e) for i in range(r)]
            total = sum(w[i]*s[i] for i in range(r))
            for j in range(q - r + 1):
                new, l = -sum(c[j][i]*s[i] for i in range(r)), c[j][r]
                total = total*l + w[r + j]*new
                s = [v*l for v in s[1:]] + [new]
            if total != 0:
                return False
    return True


step('R7 implies R29', implies(R7, R29))

# T(0), ..., T(28) from the traces of M^(2n), averaged over the torus.
B.<u, w> = QQ[]                          # u = 2cos(theta), w = 2cos(phi)
E1 = 16 - u^2 - w^2
E2 = 64 - 8*(u^2 + w^2) - (u^2 + w^2)^2 + 5*u^2*w^2
E3 = (u + w)^2*(u^2 - u*w + w^2 - 4)^2
mom = lambda k: binomial(k, k//2) if k % 2 == 0 else 0
avg = lambda f: sum(c*mom(e[0])*mom(e[1]) for e, c in f.dict().items())
ps = [B(3), E1, E1^2 - 2*E2]
while len(ps) < 29:
    ps.append(E1*ps[-1] - E2*ps[-2] + E3*ps[-3])
T = [avg(p) for p in ps]
step('T(0..5) = 3, 12, 84, 672, 5716, 50352', T[:6] == [3, 12, 84, 672, 5716, 50352])


def triple_sum(n):
    S = lambda j, q: factorial(2*j)*factorial(2*q)/(factorial(j)*factorial(q)*factorial(j + q))
    c = lambda r, m: 1 if m == 0 else (0 if r == 0 else binomial(r + m - 1, m))
    return 2*binomial(2*n, n) + 2*n*sum(
        binomial(j + k, j)*c(j, 2*p)*c(k, 2*(n - j - k - p))*S(j, n - j - k - p)*S(k, p)/(j + k)
        for j in range(n + 1) for k in range(n + 1 - j) if j + k >= 1
        for p in range(n + 1 - j - k))


step('the explicit triple sum gives T(1), ..., T(28)',
     all(triple_sum(n0) == T[n0] for n0 in range(1, 29)))
step('R7 holds at n = 0, ..., 21',
     all(sum(R7[i](k)*T[k + i] for i in range(8)) == 0 for k in range(22)))

step('R7 implies R9 (order 9, degree 15)', implies(R7, P9))
step('R14 follows from the recurrences of B^2, W and T',
     implies(RB, P14) and implies(RW, P14) and implies(R7, P14))

# ---------------------------------------------------------------- Step 4
# The Jacobian of v^2 = F(P, y) is geometrically simple: reduction at p = 11,
# y = 6.
q0 = 11
U.<Q> = GF(q0)[]
f = U([GF(q0)(c.numerator()(6))/GF(q0)(c.denominator()(6)) for c in F.list()])
step('good reduction at p = 11, y = 6', f.degree() == 10 and f.is_squarefree())
traces = []
for k in range(1, 5):
    E = GF(q0^k, 'e'); cf = [E(c) for c in f.list()]
    chi = lambda v: 0 if v == 0 else (1 if v^((q0^k - 1)//2) == 1 else -1)
    val = lambda z: sum(c*z^i for i, c in enumerate(cf))
    points = sum(1 + chi(val(z)) for z in E) + 1 + chi(cf[-1])
    traces.append(q0^k + 1 - points)
el = [QQ(1)]
for k in range(1, 5):
    el.append(sum((-1)^(i - 1)*el[k - i]*traces[i - 1] for i in range(1, k + 1))/k)
co = [(-1)^k*el[k] for k in range(5)]
co += [co[8 - k]*q0^(k - 4) for k in range(5, 9)]
V.<t> = QQ[]
cp = V(co[::-1])
step('characteristic polynomial of Frobenius as printed', cp == t^8 + 2*t^7 + 8*t^6
     + 34*t^5 - 2*t^4 + 374*t^3 + 968*t^2 + 2662*t + 14641)
step('it is irreducible', cp.is_irreducible())
C = companion_matrix(cp)
# phi(m) > sqrt(m/2), so phi(m) <= 56 implies m < 2*56^2
orders = [m for m in range(1, 2*56^2) if euler_phi(m) <= 56]
step('m-th powers of its roots are distinct whenever phi(m) <= 56',
     all((C^m).charpoly().is_squarefree() for m in orders))
print('All steps verified.')
