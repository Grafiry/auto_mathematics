"""Exact affine identities and arithmetic diagnostics for the phase estimates."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Do not use python -O")
# Equality of affine functions is checked on the origin and basis vectors.
def phase(sigma,eta,x,y,k):
    # Given eta>0, sigma<=tau<1/2, x<=cap, x-y>=sigma+eta,
    # x+y<=1/2-2eta. The identities describe the worst corners.
    d=Q(1,2)-sigma-3*eta
    upper=(1+sigma)/3-eta
    assert upper-sigma-eta==2*d/3
    U=2*upper
    K=U-sigma
    assert K+U/2==1-3*eta
    assert 1-U==Q(2,3)*(Q(1,2)-sigma)+2*eta
    m=1+sigma+y-x
    assert 1-m==(x-y-sigma-eta)+eta
    assert Q(1,2)-x-y==(Q(1,2)-2*eta-x-y)+2*eta
    # Extended mean. The two savings apply when k is strictly between
    # 2y and 1-2y. The sigma error vanishes in the limiting exponents.
    r=1+2*y+sigma-k
    assert 1-r==k-2*y-sigma
    assert -r/2+2*y==-(1-2*y-k+sigma)/2
    assert -r/2+Q(1,2)-k+2*y==-(k-2*y+sigma)/2
    # x is omitted exponent t on R2,R3
    a=2*y-x
    b=1-2*y
    D=1+y-x
    assert D-a==1-y
    assert D-3*a==1-5*y+2*x
    assert 2*b-D==1-5*y+x
    assert b-2*y-x==1-4*y-x

for index in range(-1,5):
    basis=[Q(i==index) for i in range(5)]
    phase(*basis)
print("All phase exponent identities passed")


# Reduced-fraction prime shifts, tested through square and higher powers.
def factor(n):
    d=2
    while d*d<=n:
        if n%d==0:
            a=0
            while n%d==0: n//=d; a+=1
            yield d,a
        d+=1
    if n>1: yield n,1
def mu(n):
    f=list(factor(n))
    return (-1)**len(f) if all(c==1 for p,c in f) else 0
def phi(n):
    v=n
    for p,c in factor(n): v=v//p*(p-1)
    return v
def c2(a,b): return Q(mu(a)**2*a,b*phi(a)**2)
def edge(a,b,p,k):
    # Multiply the starting ratio by p^k. Strip log p from the edge.
    m=p**k
    ratio=Q(a*m,b)
    A,B=ratio.numerator,ratio.denominator
    sign=-mu(a)*mu(A)
    assert sign!=0
    square=c2(a,b)*c2(A,B)/m
    if b%m==0:
        pred=-c2(a,b)
        if k==1: assert pred==-c2(A,B)/p
    else:
        assert b%(m//p)==0 and (b//(m//p))%p
        pred=c2(a,b)/(p-1)
        if k==1: assert pred==c2(A,B)*(p-1)/p
    assert sign*pred>0 and square==pred*pred
    return k,b%m==0
edges=Counter()
for m in range(2,101):
    fs=list(factor(m))
    if len(fs)!=1: continue
    (p,k),=fs
    for a in range(1,26):
        for b in range(1,76):
            if gcd(a,b)!=1: continue
            new=Q(a*m,b)
            if mu(a)*mu(new.numerator): edges[edge(a,b,p,k)]+=1
assert all(edges[k,sign] for k in range(1,7) for sign in (False,True))
print("Reduced prime-shift sign and exact magnitudes verified on",sum(edges.values()),"edges")

# Short Heath-Brown expansion for Z=2,3,4, represented as a vector indexed by primes.
from math import comb
def conv(a,b,N):
    out=[0]*(N+1)
    for i,v in enumerate(a):
        if v:
            for j in range(1,N//i+1):
                out[i*j]+=v*b[j]
    return out
for Z in (2,3,4):
    N=Z**7
    one=[0]+[1]*N
    muZ=[0]+[mu(n) for n in range(1,Z+1)]+[0]*(N-Z)
    powers=conv(one,muZ,N)
    base=[0]*(N+1)
    f=muZ
    for j in range(1,8):
        c=(-1)**(j-1)*comb(7,j)
        base=[s+c*t for s,t in zip(base,f)]
        if j!=7: f=conv(f,powers,N)
    # Coefficient after convolution with symbolic log(n).
    for n in range(1,N+1):
        ps=list(factor(n))
        if not ps: continue
        # sum_{d|n} base[d] log(n/d)
        for prime,_ in ps:
            answers=0
            for exp in product(*(range(e+1) for p,e in ps)):
                d=1
                v=0
                for (p,e),k in zip(ps,exp):
                    d*=p**k
                    if p==prime: v=e-k
                answers+=base[d]*v
            assert answers==(len(ps)==1)
print("Heath-Brown identity verified symbolically through 4^7 for the largest trial")



print("PASS")
