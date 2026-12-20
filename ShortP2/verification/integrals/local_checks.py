"""Exact finite models and symbolic power checks. No external dependencies."""
from fractions import Fraction as F
from math import gcd,lcm
from itertools import combinations_with_replacement as multis,product
from collections import defaultdict
assert __debug__

def phi(n):
    return sum(gcd(j,n)==1 for j in range(1,n+1))
def mu(n):
    m=1
    for p in range(2,n+1):
        if n%p:continue
        n//=p;m*=-1
        if n%p==0:return 0
    return m
def divs(n):return [j for j in range(1,n+1) if n%j==0]
def univar(R):
    G=sum(F(mu(r)**2,phi(r)) for r in range(1,R+1))
    l={r:F(mu(r)*r,phi(r))/G*sum(F(mu(j)**2,phi(j)) for j in range(1,R//r+1) if gcd(r,j)==1) for r in range(1,R+1) if mu(r)}
    assert l[1]==1
    for r,x in l.items():
        assert sum(v/lcm(r,d) for d,v in l.items())==(1/G if r==1 else 0)
    return G,l
def prod(a,b):
    t=defaultdict(F)
    for r,x in a.items():
        for d,y in b.items():
            t[lcm(r,d)]+=x*y
    return {m:v for m,v in t.items() if v}
def cost(a,b):return sum(x/m for m,x in prod(a,b).items())
def square_test():
    caps=[1,2,3,5,6,7,10,15,23,31]
    pol={r:univar(r) for r in caps}
    for R in caps:
        G,a=pol[R]
        assert cost(a,a)==1/G
        got=defaultdict(F)
        for r,x in a.items():
            for d in a:
                if gcd(d,r)>1:continue
                got[r*d]+=x*sum(a.get(g*d,F()) for g in divs(r))
        assert {m:v for m,v in got.items() if v}==prod(a,a)
        for r in caps:
            if r>R:break
            H,b=pol[r]
            assert cost(a,b)==1/G
            for j in range(1,101):
                x=sum(a.get(i,F()) for i in divs(j)); y=sum(b.get(i,F()) for i in divs(j))
                w=F(r,R)
                assert x*x>=2*w*x*y-w*w*y*y
    print('nested squares, all lcm coefficients and pointwise tangent inequality pass')
def shaped_test():
    for C,Z in ((24,3),(65,4),(96,6)):
        D=[(r,s) for r in range(1,C+1) if mu(r) for s in range(1,C+1) if r*s*s<=C and mu(s) and all(q<Z for q in divs(s) if q>1 and phi(q)==q-1)]
        assert any(gcd(r,s)>1 for r,s in D)
        G=sum(F(1,phi(r)*phi(s)) for r,s in D)
        y={(r,s):F(mu(r)*mu(s),phi(r)*phi(s))/G for r,s in D}
        lam={(r,s):r*s*sum(mu(k//r)*mu(t//s)*v for (k,t),v in y.items() if k%r==0 and t%s==0) for r,s in D}
        assert lam[1,1]==1
        for (r,s),v in lam.items():
            assert abs(v)<=F(r*s,phi(r)*phi(s))
            # Gram normal equations in original basis, without diagonalization.
            assert sum(val/(lcm(r,k)*lcm(s,t)) for (k,t),val in lam.items())==(1/G if r==s==1 else 0)
            assert all(lcm(r,k)*lcm(s,t)**2<=C*C for k,t in D)
        print('shaped Gram verified including common prime factors, size',len(D))
def signed_test():
    # Integer logarithms on a coarse mesh, treating labelled distinct
    # primes with possible equal log-cell values. Probe close to cutoffs.
    counts=defaultdict(int)
    for B,A,b,c in [(283,435,436,F(8,3)),(290,460,461,F(8,3)),(294,464,465,F(4)),(307,479,480,F(4))]:
        s=b-B;Z=A-2*s;star=(c+2)/(3*c)
        assert 2*Z>s>Z>0 and s+Z<=B and A-s>s
        def rq(u): return F(s-u,s-Z)
        def weight(u): return min(F(1),(1-c)/3+c*rq(u))
        assert weight(s)<0 and weight(Z)==1
        vals=sorted(set([Z-1,Z,Z+1,s-1,s,s+1,B-1,B,B+1]+list(range(Z,b+1,9))))
        for n in range(1,b//(Z-1)+1):
            for rest in multis(vals,n-1):
                for total in range(A,b+1):
                    last=total-sum(rest)
                    if last<Z-1 or rest and last<rest[-1]:continue
                    xs=rest+(last,)
                    marked=[u for u in xs if Z<=u<=s]
                    G=1-sum(weight(u) for u in marked) if min(xs)>=Z else F()
                    F2=1-weight(xs[0]) if n==2 and Z<=xs[0]<=s else F()
                    F3=sum(c*max(F(),rq(u)-star) for u in xs) if n==3 and len(marked)==3 else F()
                    slack=c*(total-A)/(s-Z) if n==3 and len(marked)==3 else F()
                    major=(n==1)+F2+F3+slack
                    assert F2>=0 and F3>=0 and major-F2-F3>=(n==1)
                    window=any(s<=sum(x*m for x,m in zip(xs,bits))<=B for bits in product(range(2),repeat=n))
                    if not window:assert major==G,(xs,s,B,Z)
                    if major!=G:
                        assert window and min(xs)>=Z
                        counts['requires correction']+=1
                    counts['all']+=1
                    if G<0:counts['negative G']+=1
                    if F2>0:counts['semiprime']+=1
                    if F3>0:counts['triple']+=1
                    if slack>0:counts['triple slack']+=1
    assert all(counts[k] for k in ('negative G','semiprime','triple','triple slack','requires correction'))
    print('signed classifications',dict(counts))
def sparse_shifts():
    # Check exact removal of unsupported translations prior to Fourier
    # separation, and that every repeated pair sees the same overlap.
    count=0
    for r in range(2,19):
        for s in range(2,19):
            if gcd(r,s)>1:continue
            for H in [1,2,5,9,15]:
                rho=min(F(1),F(H,r)); Q=13
                def dist(u):
                    a=(u*pow(s,-1,r))%r
                    return F(min(a,r-a),r)
                I=set(range(19,60))
                J=[j for j in range(Q+1) if dist(j)<=rho]
                support={h*s-k*r for h in range(1,H+1) for k in range(1,H+1)}&I
                assert len(J)*4>=rho*Q
                assert all(dist(h-j)<=2*rho for h in support for j in J)
                for a in J:
                    for b in J:
                        if a<=b:continue
                        q=a-b
                        assert dist(q)<=2*rho
                        assert {k+b for k in range(19-Q,60) if k+a in I and k+b in I}==I&{k-q for k in I}
                count+=1
    print('sparse-translation identities',count)
if __name__=='__main__':
    square_test()
    shaped_test()
    signed_test()
    sparse_shifts()
