"""Independent verification of numerical inequalities in gaps.tex.
Integer and Fraction arithmetic only. No imported verification programs.
Run python3 -E -B quadrature.py here. See NOTES.md for the enclosures.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path
import re
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
def down(q, places=14):
    return (q * 10**places).__floor__()
def up(q, places=14):
    return -down(-q, places)
def bracket(name, lo, hi, p=14):
    print(f"{name}: [{down(lo,p)}, {up(hi,p)}] x 10^(-{p})")
def log_bounds(x, count):
    # x positive, rational, in any range. Atanh series with geometric remainder.
    if x < 1:
        lo, hi = log_bounds(1/x,count)
        return -hi,-lo
    n = 0
    while x > 2:
        n += 1
        x /= 2
    v = (x-1)/(x+1)
    sq = v*v
    s = Q(0)
    for j in reversed(range(count)):
        s = s*sq+Q(2,2*j+1)
    l = v*s
    h = l + 2*v*sq**count/((2*count+1)*(1-sq))
    if n:
        a,b = log_two(count)
        l += n*a
        h += n*b
    return l,h
@lru_cache(None)
def log_two(count):
    return log_bounds(Q(2),count)
def profile(d):
    # u=1-t. Primitive in u is (m/p^2)log(u/(p+mu))+(p+m)/(p*(p+mu)).
    l=h=Q(0)
    for ta,tb,r0,m in ((0,d/3,2*d/3,1),(d/3,d/2,d,2)):
        p=1+r0-m
        u,v=1-ta,1-tb
        a,b=log_bounds(u*(p+m*v)/(v*(p+m*u)),24)
        z=(p+m)/p*(1/(p+m*u)-1/(p+m*v))
        l += z + m*a/p**2
        h += z + m*b/p**2
    return 1/(1+h),1/(1+l)
for d,goal in [(Q(1,2),Q('.953481')),(Q(3,10),Q('.983002'))]:
    bounds=profile(d)
    bracket('C('+str(d)+')',*bounds)
    assert 0 < bounds[0] <= bounds[1] < goal

# Build the 3-by-3 form using polygon cross-sections only.
polygons=[
 [(0,0),(Q(1,3),0),(Q(1,3),Q(1,5)),(0,Q(1,5))],
 [(Q(1,5),Q(1,5)),(Q(3,10),Q(1,5)),(Q(1,4),Q(1,4))],
 [(0,Q(1,5)),(Q(1,5),Q(1,5)),(Q(1,9),Q(2,9))]]
polygons=[[(Q(x),Q(y)) for x,y in tri] for tri in polygons]
def cuts(poly,dim,t):
    points=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        if (a[dim]-t)*(b[dim]-t)<0:
            points.append(a[1-dim]+(b[1-dim]-a[1-dim])*(t-a[dim])/(b[dim]-a[dim]))
    if not points: return Q(0)
    assert len(points)==2
    return abs(points[1]-points[0])
def slices(dim,i,j=None):
    knots=sorted({pt[dim] for poly in polygons for pt in poly})
    z=Q(0)
    for a,b in zip(knots,knots[1:]):
        def v(k):
            t = a+(b-a)*k/4
            return cuts(polygons[i],dim,t)*(1 if j==None else cuts(polygons[j],dim,t))
        # Quadratic-exact open three-point rule.
        z += (b-a)*(2*v(1)-v(2)+2*v(3))/3
    return z
A=[slices(1,i) for i in range(3)]
assert A==[slices(0,i) for i in range(3)]==[Q(1,15),Q(1,400),Q(1,450)]
B=[[(A[i] if i==j else Q(0))+slices(1,i,j)-slices(0,i,j)
    for j in range(3)] for i in range(3)]
def det(M):
    return sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-
                        M[1][(i+2)%3]*M[2][(i+1)%3]) for i in range(3))
assert det(B)>0 and B[0][0]>0 and B[0][0]*B[1][1]>B[0][1]**2
z=[det([[A[i] if j==k else B[i][j] for j in range(3)] for i in range(3)])/det(B)
   for k in range(3)]
assert z==[Q(n,255833887) for n in (229010565,273672000,248832000)]
assert min(z)>0 and max(z)<Q('1.07')
base=1-sum(x*y for x,y in zip(z,A))
assert base==Q(239329376,255833887)
print("Gram",B)
print("Cramer solution",z)
a0=Q('.82236')
assert a0<1-Q('1.07')/3+z[0]/5

# Different mesh, rigorous logs by range reduction. Upper bound included for scale.
intervals=4096
marks=marksH=0
for i in range(intervals):
    t=Q(1,5)+Q(i,45*intervals)
    u=t+Q(1,45*intervals)
    l,_=log_bounds((1-4*u)/(5*u-1),10)
    assert l>=0
    marks+=down((6*t-Q(7,6))*l/(1+l)/(45*intervals),18)
    if i==0: ratio=1
    else:
        _,h=log_bounds((1-4*t)/(5*t-1),10)
        ratio=h/(1+h)
    marksH+=up((6*u-Q(7,6))*ratio/(45*intervals),18)
marks=Q(marks,10**18)
marksH=Q(marksH,10**18)
bracket("Marked integral",marks,marksH)
assert marks>Q('.00087767')
phase=base-Q(3,4)*a0**2*Q('.00087767')
bracket("Rational upper limit in the phase statement",phase,phase)
assert phase<Q('.935043')

# Parse the manuscript directly. The signed coefficients are exact integers / 10^11.
tex=(Path(__file__).resolve().parent/'../gaps.tex').read_text()
raw=re.search(r'\\begin\{verbatim\}(.*?)\\end\{verbatim\}',tex,re.S).group(1)
B=list(map(int,raw.split()))
assert len(B)==15
D=10**11
K=list(range(1,30,2))
a=[(-1)**j*k*w for j,(k,w) in enumerate(zip(K,B))]
mag=Q(sum(map(abs,B)),D)
assert mag<Q('.8')
# pi/4=atan(1/2)+atan(1/3)
def atan(n,order=60):
    l=sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(order))
    return l,l+Q(1,(2*order+1)*n**(2*order+1))
A2,A3=atan(2),atan(3)
pi_lo,pi_hi=[4*(x+y) for x,y in zip(A2,A3)]
S=10**32
p=down(pi_lo,32)
assert p==down(pi_hi,32) and 3<pi_lo<pi_hi<Q(22,7)
origin=Q(10,D)*sum(Q(w,k*k) for k,w in zip(K,a))
bracket("F(0)",origin/pi_hi,origin/pi_lo,18)
assert origin/pi_hi>1
assert Q(8,5)**42/factorial(42)<Q(1,S)
L=2**16
E=10**18
# For |y| on the grid, sum |(a_j/D)/(k_j^2-100y^2)| <= L*mag away from poles.
assert 4*E*(32*L+16+L)/S < 1
@lru_cache(8192)
def cosine_core(num,den):
    assert 0<=2*num<=den
    x=p*num//den
    f=c=S
    for j in range(1,21):
        f=f*x*x//(S*S*(2*j)*(2*j-1))
        c+=(-1)**j*f
    return c
def cosine(num,den):
    num%=2*den
    num=min(num,2*den-num)
    if 2*num>den: return -cosine_core(den-num,den)
    return cosine_core(num,den)
@lru_cache(64)
def F(i):
    v=0
    for k,u,b in zip(K,a,B):
        den=(k*L)**2-(10*i)**2
        if den==0:
            return 5*b*E//(2*D)
        v+=u*L**2*S//(den*D)
    return 10*v*cosine(5*i,L)*E//(p*S)
@lru_cache(64)
def G(i):
    return E*sum(u*cosine(k*i,5*L) for k,u in zip(K,B))//(D*S)
pi0=Q(22,7)
Fi=[2*mag*(2*pi0)**d*Q(5,2)**(d+1)/(d+1) for d in (2,4)]
Gi=[sum(Q(abs(b),D)*(k*pi0/5)**d for k,b in zip(K,B)) for d in (2,4)]
assert Fi[0]<400 and Fi[1]<50000 and Gi[0]<4 and Gi[1]<1000

def integral(f,p0,p1,second,fourth,positive):
    # Inputs p0,p1 are integer grid indices. Signed Simpson on sign-certified
    # cells and the raised convex chord elsewhere. Node error <= 2/E.
    cells=[0,0,0]
    def part(left,right):
        a,b=f(left),f(right)
        q=right-left
        h=Q(q,L)
        if q>1 and (8*L**2*(min(a,b)-2)>second*q*q*E or
                    -8*L**2*(max(a,b)+2)>second*q*q*E):
            if a<0 and positive:
                cells[2]+=1
                return Q(0)
            cells[0]+=1
            val=abs(a+4*f((left+right)//2)+b)
            return h*(Q(val,6*E)+Q(2,E)+fourth*h**4/2880)
        if q>1:
            m=(left+right)//2
            return part(left,m)+part(m,right)
        cells[1]+=1
        value=(max(a,0)+max(b,0) if positive else abs(a)+abs(b))
        return h*(Q(value,2*E)+Q(2,E)+second*h*h/8)
    step=L//1024
    assert (p1-p0)%step==0
    y=2*sum(part(i,i+step) for i in range(p0,p1,step))
    print(f.__name__,"cells [Simpson, convex chord, negative part omitted]",cells)
    return y
J=integral(G,L,5*L//2,4,1000,True)
R=10
main=integral(F,0,R*L,400,50000,False)
# Tail by six exact signed moments and one geometric remainder.
tail=Q(0)
for j in range(7):
    if j<6:
        top=abs(sum(u*k**(2*j) for u,k in zip(a,K)))
    else:
        top=sum(abs(u)*k**(2*j) for u,k in zip(a,K))/(1-Q(max(K)**2,100*R**2))
    tail+=Q(20,D*pi_lo)*(top/(Q(100)**(j+1)*(2*j+1)*R**(2*j+1)))
print("J upper x 10^-14:",up(J))
print("L1 main, tail, total upper x 10^-14:",up(main),up(tail),up(main+tail))
assert J<Q('.03129456') and main+tail<Q('.7485832')
paper=Q('.935043')*Q('.7485832')/(1-3*Q('.03129456'))
assert paper==Q(874946851347,1132645400000)<Q('.772481')
print("Final rational upper bound",paper)
print("Margin to 0.772481",Q('.772481')-paper)
print('PASS')
