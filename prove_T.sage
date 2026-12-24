# Creative telescoping for T(n). Run with full SageMath + ore_algebra.
# NOT yet run to completion: may take hours or run out of memory.
# c, d are cosines of independent uniform angles.
# G(x) = average of Q'(x)/Q(x) = -Sum_{n>=1} T(n) x^(n-1) / 4^n
from ore_algebra import OreAlgebra
K = QQ['x','c','d'].fraction_field(); x,c,d = K.gens()
A = OreAlgebra(K,'Dx','Dc','Dd'); Dx,Dc,Dd = A.gens()
E1 = 3 - c*d
E2 = 1 - 4*c*d - c^2*d^2 + 5/4*(c+d)^2
E3 = (1+c*d+c+d)*(c*d-(c+d)/2)^2
Q = 1 - E1*x + E2*x^2 - E3*x^3
f = Q.derivative(x)/Q   # integration weight 1/sqrt((1-c^2)(1-d^2))
I = A.ideal([Dx - f.derivative(x)/f,
             Dc - (f.derivative(c)/f + c/(1-c^2)),
             Dd - (f.derivative(d)/f + d/(1-d^2))])
J, certs1 = I.ct(Dd, certificates=True, infolevel=1)
save((J,certs1), 'step1')
L, certs2 = J.ct(J.ring().gens()[1], certificates=True, infolevel=1)
save((L,certs2), 'step2')
print(L.gens())
