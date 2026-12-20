"""Finite adversarial tests of the Selberg, mask and marking identities.
These target algebra and edge conventions and do not estimate asymptotic error terms.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import gcd,lcm,prod
if not __debug__: raise RuntimeError('assertions required')
def primes_of(n):
    for p in range(2,n+1):
        if n%p==0:
            yield p
            while n%p==0: n//=p
            if n==1: break
def mu(n):
    p=list(primes_of(n))
    return (-1)**len(p) if prod(p)==n else 0
def phi(n):
    for p in primes_of(n): n=n//p*(p-1)
    return n
def square(n):
    G=sum(Q(mu(r)**2,phi(r)) for r in range(1,n+1))
    return G,{r:Q(r)*sum(Q(mu(q//r)*mu(q),phi(q)) for q in range(r,n+1,r))/G for r in range(1,n+1)}
def gram(x,y):
    return sum(a*b/lcm(i,j) for i,a in x.items() for j,b in y.items())
def selberg():
    for n in (2,3,6,11,22,41):
        G,L=square(n)
        assert L[1]==1 and gram(L,L)==1/G
        cc1=Counter();cc2=Counter()
        for i,a in L.items():
            for j,b in L.items():
                cc1[lcm(i,j)]+=a*b
        for r,a in L.items():
            for s in range(1,n+1):
                if gcd(r,s)==1:
                    cc2[r*s]+=a*sum(L[g*s] for g in range(1,n//s+1) if r%g==0)
        assert cc1==cc2
        for w in range(1,n+1):
            g,l=square(w)
            assert gram(L,l)==1/G and gram(l,l)==1/g
    for bound,z in ((50,3),(70,5),(144,7)):
        D=[(i,j) for j in range(1,bound+1) if mu(j) and all(p<z for p in primes_of(j)) for i in range(1,bound//(j*j)+1) if mu(i)]
        assert any(gcd(i,j)>1 for i,j in D)
        G=sum(Q(1,phi(i)*phi(j)) for i,j in D)
        coeff={(r,s):r*s/G*sum(Q(mu(i//r)*mu(j//s)*mu(i)*mu(j),phi(i)*phi(j)) for i,j in D if i%r==j%s==0) for r,s in D}
        assert coeff[1,1]==1
        assert all(abs(v)<=Q(r*s,phi(r)*phi(s)) for (r,s),v in coeff.items())
        val=sum(u*v/(lcm(i,r)*lcm(j,s)) for (i,j),u in coeff.items() for (r,s),v in coeff.items())
        assert val==1/G
    print('Selberg pairings, least common multiple expansion and joint Gram identities passed')
def mask():
    cases=0
    for r in range(1,20):
        for s in range(1,20):
            if gcd(r,s)!=1: continue
            a=pow(s,-1,r)
            for H in (1,2,4,5,10,16):
                K=2*max(r,s)
                I=range(K,2*K)
                weights=Counter(i*s-j*r for i in range(1,H+1) for j in range(1,H+1))
                def residue(k): return min(a*k%r,-a*k%r)
                for Q0 in (1,4,9):
                    J=[j for j in range(Q0+1) if residue(j)<=H]
                    admissible=[k for k in range(K-Q0,2*K) if residue(k)<=2*H]
                    base=Counter({k:weights[k]*len(J) for k in I})
                    shift=Counter()
                    for j in J:
                        for k in admissible:
                            if k+j in I: shift[k+j]+=weights[k+j]
                    assert base==shift
                    for i,j in combinations(J,2):
                        q=j-i
                        assert residue(q)<=2*H
                        assert {k+i for k in range(K-Q0,2*K) if k+i in I and k+j in I}==set(I).intersection(k-q for k in I)
                    cases+=1
    print('shift mask cases',cases)
def partitions(n,minimum):
    yield (n,)
    for first in range(minimum,n//2+1):
        for tail in partitions(n-first,first): yield (first,)+tail
def marking():
    counts=Counter()
    # Abstract additive exponents. Equal exponents represent distinct primes
    # in the model, so equality at every cutoff gets tested.
    for B in range(21,32):
        for s in range(1,B):
            for Z in range(1,s):
                ap=2*s+Z;bp=s+B
                if not (s<2*Z and 0<=bp-ap<=2): continue
                for t in range(ap,bp+1):
                    for parts in partitions(t,Z):
                        has_split=any(s<=sum(v)<=B for m in range(1,len(parts)) for v in combinations(parts,m))
                        for c in [Q(1),Q(8,3),Q(4)]:
                            K=(2+c)/(3*c)
                            raw=[Q(s-q,s-Z) for q in parts if q<=s]
                            G=1-sum(min(1,(1-c)/3+c*x) for x in raw)
                            F2=F3=0
                            F=int(len(parts)==1)
                            if len(parts)==2 and parts[0]<=s:
                                assert parts[1]>s
                                F2=c*max(0,K-raw[0])
                                F+=F2
                            if len(parts)==3 and parts[-1]<=s:
                                F3=c*sum(max(0,x-K) for x in raw)
                                F+=F3+c*(t-ap)/(s-Z)
                            assert F-F2-F3>=int(len(parts)==1)
                            if not has_split: assert G==F
                            counts['split' if has_split else 'no split']+=1
                            counts['positive F3']+=int(F3>0)
                            counts['negative raw coefficient']+=int(G<0)
    print('marking cases',counts)
selberg()
mask()
marking()
