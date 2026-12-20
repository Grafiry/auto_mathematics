"""Independent exact arithmetic certificate for the constants in gaps.tex.
Pure Python 3.10+. No imports from the manuscript's verification scripts.
Sine-integral and Chebyshev antiderivatives replace its trigonometric grids.
Run from this directory (all paths below are relative to the script).
"""
import ast
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Do not use python -O")
SRC=Path(__file__).resolve().parents[1]
tex=(SRC/'gaps.tex').read_text()
integers=list(map(int,tex.split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0].split()))
assignments=ast.parse((SRC/'verify.py').read_text()).body
lists=[ast.literal_eval(a.value) for a in assignments if isinstance(a,ast.Assign) and
       any(isinstance(x,ast.Name) and x.id=='w' for x in a.targets)]
assert lists==[integers] and len(integers)==15
scale=10**11
b=[Q(j,scale) for j in integers]
klist=list(range(1,30,2))
a=[(-1)**j*k*c for j,(k,c) in enumerate(zip(klist,b))]
assert sum(map(abs,b)) < Q(4,5)
print("All 15 coefficient numerators in source and verification agree")

def report(label,X,n=15):
    def dec(m):
        s,f=divmod(m,10**n)
        return str(s)+'.'+str(f).zfill(n)
    x,y=X
    assert 0<=x<=y
    print(label, "["+dec(x*10**n//1)+", "+dec(-((-y)*10**n//1))+"]")

# Inclusive rational intervals
def pt(x): return (Q(x),Q(x))
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[1],-x[0]
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    z=[a*b for a,b in product(x,y)]
    return min(z),max(z)
def sc(c,x): return mul(pt(c),x)
def div(x,y):
    assert 0<y[0]<=y[1]
    return mul(x,(1/y[1],1/y[0]))
def mag(x): return (0 if x[0]<=0<=x[1] else min(map(abs,x)),max(map(abs,x)))
def accum(seq):
    out=pt(0)
    for z in seq: out=add(out,z)
    return out
def root(x):
    assert 0<=x[0]<=x[1]
    D=10**62
    return Q(isqrt(D**2*x[0]//1),D),Q(isqrt(D**2*x[1]//1)+1,D)
def rounded(x,N):
    return Q(x[0]*N//1,N), Q(-((-x[1])*N//1),N)

# pi/4 = atan(1/2)+atan(1/3), using positive acute angles with tangent sum 1.
def arctan_inv(d):
    low=sum(Q((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(140))
    return low,low+Q(1,281*d**281)
pi=rounded(sc(4,add(arctan_inv(2),arctan_inv(3))),10**75)
assert Q(3)<pi[0]<pi[1]<Q(22,7) and pi[1]-pi[0]<Q(1,10**74)
F0=div(pt(10*sum(c/k**2 for k,c in zip(klist,a))),pi)
report("F(0)",F0,19)
assert F0[0]>1

# Logarithms from a geometric remainder. Here 1 <= q <= 2 in the marked sum.
def ln(q,n=50):
    q=Q(q)
    if q<1: return neg(ln(1/q,n))
    v=(q-1)/(q+1)
    assert 0<=v<1
    t=v
    s=0
    for j in range(n):
        s+=2*t/(2*j+1)
        t*=v*v
    return s, s+2*t/((2*n+1)*(1-v*v))

# Explicit primitive on r=A-mt, s=1+A.
# [m/(s-m)^2] log((s-mt)/(1-t)) + s/((m-s)(s-mt))
def profile(d):
    total=pt(1)
    for lo,hi,m,s in [(0,d/3,1,1+2*d/3),(d/3,d/2,2,1+d)]:
        ratio=(s-m*hi)*(1-lo)/((1-hi)*(s-m*lo))
        v=sc(m/(s-m)**2,ln(ratio))
        v=add(v,pt(s/(m-s)*(1/(s-m*hi)-1/(s-m*lo))))
        assert v[0]>0
        total=add(total,v)
    return div(pt(1),total)
for d,upper in [(Q(1,2),Q(".953481")),(Q(3,10),Q(".983002"))]:
    p=profile(d)
    report("C("+str(d)+")",p)
    assert p[1]<upper

# Gram matrix from convex polygon vertices, by integrating exact section lengths.
# No hardcoded triangle heights or norms. The three interior nodes integrate quadratics.
v=Q(1,5)
polys=[[(0,0),(Q(1,3),0),(Q(1,3),v),(0,v)],
       [(v,v),(Q(3,10),v),(Q(1,4),Q(1,4))],
       [(0,v),(v,v),(Q(1,9),Q(2,9))]]
def sec(poly,axis,t):
    ends=[]
    for p,q in zip(poly,poly[1:]+poly[:1]):
        if (p[axis]-t)*(q[axis]-t)<0:
            lam=(t-p[axis])/(q[axis]-p[axis])
            ends.append(p[1-axis]*(1-lam)+q[1-axis]*lam)
    assert len(ends) in (0,2)
    return abs(ends[0]-ends[1]) if ends else 0
A=[0]*3
B=[[0]*3 for _ in range(3)]
for axis in [0,1]:
    knots=sorted(set(p[axis] for poly in polys for p in poly))
    totals=[0]*3
    for left,right in zip(knots,knots[1:]):
        for pos,weight in [(1,3),(3,2),(5,3)]:
            point=left+(right-left)*Q(pos,6)
            mass=(right-left)*Q(weight,8)
            h=[sec(poly,axis,point) for poly in polys]
            for i in range(3):
                totals[i]+=mass*h[i]
                for j in range(3):
                    B[i][j]+=(2*axis-1)*mass*h[i]*h[j]
    if axis==0: A=totals
    else: assert totals==A
for j,area in enumerate(A): B[j][j]+=area
assert A==[Q(1,15),Q(1,400),Q(1,450)]
assert B==[[Q(17,225),-Q(1,2000),-Q(1,2250)],
           [-Q(1,2000),Q(31,12000),Q(23,121500)],
           [-Q(1,2250),Q(23,121500),Q(151,60750)]]
def det(B):
    (a,b,c),(d,e,f),(g,h,i)=B
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
assert B[0][0]>0 and B[0][0]*B[1][1]-B[0][1]**2>0 and det(B)>0
z=[det([[A[i] if j==n else B[i][j] for j in range(3)] for i in range(3)])/det(B)
   for n in range(3)]
assert z==[Q(m,255833887) for m in (229010565,273672000,248832000)]
assert all(0<x<Q("1.07") for x in z)
base=1-sum(x*y for x,y in zip(z,A))
a0=Q(".82236")
assert base==Q(239329376,255833887) and a0<1-Q("1.07")/3+z[0]/5
print('Polygon areas, Gram entries, positive-definiteness, minimizer and base cost verified')

# Marked integral after u=(2-9y)/y, weight (9-7u)/(3(9+u)^3).
# Integrate this weight exactly. The remaining function increases from zero to one.
def measure_primitive(u): return 7/(3*(9+u))-12/(9+u)**2
ln2=ln(Q(2),16)
def fraction(u):
    if u==1: return pt(1)
    t=(1+u)/(1-u)
    e=t.numerator.bit_length()-t.denominator.bit_length()
    if t < 2**e: e-=1
    assert e>=0 and 1<=t/2**e<2
    x,y=add(sc(e,ln2),ln(t/2**e,16))
    return x/(1+x),y/(1+y)
def marked(N):
    out=[0,0]
    old=pt(0)
    p=measure_primitive(Q(0))
    for i in range(1,N+1):
        u=Q(i,N)
        new=fraction(u)
        q=measure_primitive(u)
        assert q>p and new[0]>=old[1]
        a,b=rounded(((q-p)*old[0],(q-p)*new[1]),10**22)
        out[0]+=a
        out[1]+=b
        old,p=new,q
    return tuple(out)
I=marked(4096)
report('Marked integral',I)
assert I[0]>Q(".00087767")
cost=base-Q(3,4)*a0**2*Q(".00087767")
report('Strong phase using reported lower bound',pt(cost))
assert cost<Q(".935043")

# Polynomial arithmetic in ascending degree. Sturm via primitive integer remainders.
def trim(X):
    while X and X[-1]==0: X.pop()
    return X
def normalize(X):
    X=trim(X)
    if not X: return []
    L=lcm(*(x.denominator for x in X))
    p=[int(x*L) for x in X]
    g=gcd(*p)
    return [x//g for x in p]
def plus(X,Y):
    n=max(len(X),len(Y))
    return trim([a+b for a,b in zip(X+[0]*(n-len(X)),Y+[0]*(n-len(Y)))])
def times(X,Y):
    R=[0]*(len(X)+len(Y)-1)
    for j,x in enumerate(X):
        for h,y in enumerate(Y): R[j+h]+=x*y
    return trim(R)
def sign_at(X,t):
    # Horner scaled by a positive denominator power.
    v=0
    d=1
    for c in reversed(X):
        v=v*t.numerator+c*d
        d*=t.denominator
    return (v>0)-(v<0)
def sturm(p):
    a=normalize(p)
    b=normalize([j*a[j] for j in range(1,len(a))])
    seq=[a]
    while b:
        seq.append(b)
        m=a[:]
        while len(m)>=len(b):
            ratio=Q(m[-1],b[-1])
            shift=len(m)-len(b)
            for i,x in enumerate(b):
                m[i+shift]-=x*ratio
            trim(m)
        a,b=b,normalize([-x for x in m])
    assert len(seq[-1])==1 # in particular, all roots simple
    return seq
def isolate(X,lo,hi):
    seq=sturm(X)
    def V(t):
        vals=[sign_at(p,t) for p in seq]
        assert vals[0]!=0
        vals=[v for v in vals if v]
        return sum(x!=y for x,y in zip(vals,vals[1:]))
    ans=[]
    stack=[(lo,hi,V(lo),V(hi))]
    while stack:
        l,r,n,m=stack.pop()
        if n==m: continue
        assert n>m
        if n-m==1 and r-l<Q(1,10**53):
            ans.append((l,r))
            continue
        t=(l+r)/2 # no endpoint or bisection is a root in this instance
        w=V(t)
        stack.extend([(t,r,w,m),(l,t,n,w)])
    assert len(ans)==V(lo)-V(hi)
    return ans
def horner(p,x):
    v=pt(0)
    for c in reversed(p): v=add(pt(c),mul(v,x))
    return v
def cheby(second):
    T=[[1],[0,2 if second else 1]]
    for j in range(2,30):
        T.append(plus(times([0,2],T[-1]),[-x for x in T[-2]]))
    return T
T=cheby(False)
U=cheby(True)
PG=[]
DG=[]
for k,c in zip(klist,b):
    assert not any(T[k][::2]) and not any(U[k-1][1::2])
    PG=plus(PG,[c*j for j in T[k][1::2]])
    DG=plus(DG,[c*j/k for j in U[k-1][::2]])
# z=cos(pi v/5)^2, z(1)=(3+sqrt(5))/8, z(5/2)=0.
zmax=sc(Q(1,8),add(pt(3),root(pt(5))))
rootsG=isolate(PG,Q(0),Q(1))
assert all(y<zmax[0] or x>zmax[1] for x,y in rootsG)
points=[zmax]+[x for x in reversed(rootsG) if x[1]<zmax[0]]+[pt(0)]
def G_primitive(x):
    return div(sc(5,mul(root(sub(pt(1),x)),horner(DG,x))),pi)
def variation(points):
    return accum(mag(sub(b,a)) for a,b in zip(points,points[1:]))
gvals=list(map(G_primitive,points))
# J=integral G + integral |G| on [1, 5/2].
J=add(sub(gvals[-1],gvals[0]),variation(gvals))
print("Interior zeros splitting G on [1,5/2]",len(points)-2)
report('Exterior positive area',J,19)
assert J[1]<Q(".031294552242")

# F numerator in t=100*y^2 and poles. All removable values there are nonzero.
PF=[]
for k,c in zip(klist,a):
    p=[c]
    for h in klist:
        if h!=k: p=times(p,[h*h,-1])
    PF=plus(PF,p)
assert all(sign_at(normalize(PF),Q(k*k)) for k in klist)
R=8
rootsF=isolate(PF,Q(0),Q(100*R*R))
ys=[sc(Q(1,10),root(x)) for x in rootsF]
ys+= [pt(Q(i,10)) for i in range(31,10*R,2)]
ys=sorted([pt(0),*ys,pt(R)])
assert all(l[1]<r[0] for l,r in zip(ys,ys[1:]))
print("F numerator roots on [0,8]",len(rootsF),"all interior zeros",len(ys)-2)

# Si(pi*t) via integer interval recurrence. For fixed q approximating pi*t,
# the (positive) nth Taylor term satisfies t_(n+1)/t_n =
# q^2 * (2n+1) / ((2n+2)(2n+3)^2).
@lru_cache(None)
def Si(t):
    if t<0: return neg(Si(-t))
    if not t: return pt(0)
    S=10**190
    q=t*pi[0]*S//1
    assert 0<=q<180*S
    err=t*pi[1]-Q(q,S) # |Si'|<=1
    l=u=q
    a=b=0
    for j in range(400):
        if j%2:
            a-=u
            b-=l
        else:
            a+=l
            b+=u
        num=q*q*(2*j+1)
        den=S*S*(2*j+2)*(2*j+3)**2
        l,u=l*num//den,-((-u)*num//den)
    # Terms from index 400 on decrease, next sign positive.
    assert q < (2*400+2)*S
    interval=Q(a,S)-err, Q(b+u,S)+err
    assert interval[1]-interval[0]<Q(1,10**60)
    return rounded(interval,10**60)
def F_primitive(y):
    mid=sum(y)/2
    z=accum(sc(c,add(Si(5*mid-Q(k,2)),Si(5*mid+Q(k,2)))) for k,c in zip(klist,b))
    # Uniform |F| < 4.
    eps=2*(y[1]-y[0])
    return rounded(add(div(z,sc(2,pi)),(-eps,eps)),10**48)
body=sc(2,variation([F_primitive(y) for y in ys]))
report('Integral |F| on [-8,8]',body,19)
# Tail geometric expansion retaining eight signed moments.
N=8
mom=sum(abs(sum(j*k**(2*n) for j,k in zip(a,klist)))/
        (100**(n+1)*(2*n+1)*R**(2*n+1)) for n in range(N))
last=sum(abs(j)*k**(2*N) for j,k in zip(a,klist))
mom+=last/(1-Q(29**2,100*R**2))/(100**(N+1)*(2*N+1)*R**(2*N+1))
tail=20*mom/pi[0]
report('Upper bound on both F tails',pt(tail),19)
total=body[1]+tail
report('Independent upper bound on full L1',pt(total),19)
assert total < Q(".748583167148")
gap=Q(".935043")*Q(".7485832")/(1-3*Q(".03129456"))
assert gap<Q(".772481")
report("Gap using stated rounded inputs",pt(gap),19)
print("PASS")
