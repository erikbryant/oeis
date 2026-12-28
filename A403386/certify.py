"""Certificates for Theorem density of die_walks.tex, primes 7 <= p < hi.

For each prime p, find m with at most two base-p digits, leading digit >= (p+1)/2,
and p | H(m), where H(m) = V_m(e*), e* = (1-3P)(2-P).  H(m) mod p is computed by
the Cartier recursion of Theorem cartier: V_{pm+r}(h) = V_m(Gamma_r h) mod p, with
Gamma_r read off from the coefficients of F^((p-1)/2), and V_0 from eq. (V0).
By Theorem reduction, such an m implies p | T(n) for almost all n.
Each prime is also classified into case (a) or (b) by whether p | W(r) for some r < p.

Usage: python3 certify.py LO HI     (requires python-flint)
"""
import flint, sys, time
from fractions import Fraction as Fr
from math import comb
MON=[(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)]
IDX={m:i for i,m in enumerate(MON)}
def G_of(p):
    ctx = flint.nmod_mpoly_ctx.get(('P','y'), modulus=p)
    P,y = ctx.gens()
    F = (1-3*P)*(P-2)*(P*P-P+2-16*y)*(((1-P)*(1+P*P)-4*y*(1+2*P))**2-4*y*P*P*(1-3*P)**2)
    return {k:int(v) for k,v in (F**((p-1)//2)).to_dict().items()}
def Lam(G,p,r,h):
    out=[0]*6
    for i,(a0,b0) in enumerate(MON):
        if not h[i]: continue
        for o,(a1,b1) in enumerate(MON):
            c=G.get((p*a1+p-1-a0, p*b1+r-b0),0)
            if c: out[o]=(out[o]+c*h[i])%p
    return out
def certify(p):
    G=G_of(p)
    u0=[x.numerator*pow(x.denominator,-1,p)%p for x in [Fr(-7,10),Fr(-9,10),Fr(-3,10),Fr(-1,10)]]+[0,0]
    es=[2%p,(-7)%p,3,0,0,0]
    V0=lambda h: sum(a*b for a,b in zip(u0,h))%p
    assert V0(es)==4%p
    hi=range((p+1)//2,p)
    # sanity: high digits map O into <e*>  (check on e* and omega)
    om=[1,(-5)%p,3,(-1)%p,0,10]
    for s in hi:
        for h in (es,om):
            img=Lam(G,p,s,h);
            assert img[3]==img[4]==img[5]==0 and (img[0]*3-img[2]*2)%p==0 and (img[1]*3+img[2]*7)%p==0
    for s in hi:
        if V0(Lam(G,p,s,es))==0: return ('single',s)
    hd=[Lam(G,p,d,es) for d in range(p)]
    for s in hi:
        for d in range(p):
            if V0(Lam(G,p,s,hd[d]))==0: return ('pair',d,s)
    return None
def Wmod(p):
    # W(r) = sum_k C(r,k) 3^(r-k) c_k^2, c_k central trinomial
    c=[1,1]
    for k in range(2,p): c.append(((2*k-1)*c[-1]+3*(k-1)*c[-2])//k)
    return [sum(comb(r,k)*3**(r-k)*c[k]**2 for k in range(r+1))%p for r in range(p)]
if __name__=='__main__':
    lo,hi_=int(sys.argv[1]),int(sys.argv[2])
    primes=[q for q in range(max(lo,7),hi_) if all(q%t for t in range(2,int(q**.5)+1))]
    A=[];B=[];fail=[]
    for p in primes:
        cert=certify(p)
        if cert is None: fail.append(p); print('NO CERT',p,flush=True); continue
        (A if 0 in Wmod(p) else B).append(p)
        m=cert[1] if cert[0]=='single' else cert[1]+cert[2]*p
        print(p,'m =',m,'digits (low first):',cert[1:],'case a' if p in A else 'case b',flush=True)
    print('failures',fail); print('case (a):',A); print('case (b):',B)
