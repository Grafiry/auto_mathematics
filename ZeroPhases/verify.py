"""All finite comparisons in the phase and asymptotic gap paper.
Python 3.10+, standard library. No prime or zero tables are needed.
"""
from fractions import Fraction as Q
from math import factorial
if not __debug__: raise RuntimeError("Use ordinary Python without -O or -OO")
def ceiling(x):
    return -(-x.numerator//x.denominator)

def constant(d):
    # Lower sum for the two rational integrals in the optimal norm.
    h=2*d/3
    scale=10**20
    N=50000
    s=0
    for j in (0,1):
        start=d*j/3
        step=d/(3*N*(1+j))
        for i in range(N):
            t=start+step*i
            r=d*(2+j)/3-(1+j)*t
            assert 0<=t<=d/2 and r>=0
            s+=step*(1+j)*t*scale//((1-t)*(1+r)**2)
    return Q(scale,scale+s)
half=constant(Q(1,2))
three=constant(Q(3,10))
print("upper phase ratios in 1e-9 units at d=1/2 and 3/10",ceiling(half*10**9),ceiling(three*10**9))
assert half<Q('.953481') and three<Q('.983002')
S=10**20
PI=314159265358979323846
def atan(n):
    return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(40))
val=16*atan(5)-4*atan(239)
assert PI+Q(1,10**10)<S*val<PI+1-Q(1,10**10)
assert 20*S < 5**81*Q(1,10**10)
def trig(a,b,m):
    x=Q(PI*a,S*b)
    assert 0<5*10**4*x<16 and Q(17,10)**32*S*100000<factorial(32)
    u,v=[int(S*sum((-1)**(j//2)*x**j/factorial(j) for j in range(i,32,2))) for i in [0,1]]
    x,y=S,0
    for j in range(m+1):
        yield x
        x,y=(x*u-y*v)//S,(x*v+y*u)//S
w=[38015079399,24585557946,8018076601,-1316394334,-2092591209,-40144054,
   571751866,80653952,-116426902,-14732447,13393581,-1327755,410765,-258991,-844868]
D=10**11
K=Q(5,2)
odd=list(range(1,30,2))
a=[Q((-1)**i*k*v,D) for i,(k,v) in enumerate(zip(odd,w))]
mag=Q(sum(map(abs,w)),D)
pi=Q(PI,S)
assert mag<Q('.8')
assert 10/(pi+Q(1,S))*sum(v/(k*k) for k,v in zip(odd,a))>1
assert 4*Q(22,7)**2*2*K**3*mag/3 < 400
assert sum(abs(v)*k*k for k,v in zip(odd,w))*Q(22,35)**2<4*D
# Majorize the entire positive part outside the target interval.
M=100000
E=10**12
def exterior():
    cos=list(trig(1,5*M,10*M))
    assert Q(8*10*M,S)*mag<Q(1,10**13)
    vals=[sum(v*cos[(i*k)%(10*M)] for k,v in zip(odd,w))//(S//10)
            for i in range(M,5*M//2+1)]
    return Q(sum(max(0,l+52)+max(0,r+52) for l,r in zip(vals,vals[1:])),M*E)
area=exterior()
print("exterior area in 1e-12 units",ceiling(E*area))
assert area<Q('.03129456')

def norm():
    R=8;L=50000
    cos=list(trig(5,L,2*L//5-1))
    assert 5*len(cos)==2*L
    weights=[(-1)**j*k*v*S*L**2 for j,(k,v) in enumerate(zip(odd,w))]
    den=[(k*L)**2 for k in odd]
    def point(i):
        k,r=divmod(i*10,L)
        if r==0 and k%2 and k<=odd[-1]:
            return 5*w[(k-1)//2]*(E//D)//2
        u=100*i*i
        tot=sum(v//(b-u) for v,b in zip(weights,den))
        return (10*E*tot*cos[i%len(cos)])//(S*PI*D)
    assert Q(2*10**4)*8/S < Q('2e-14')
    assert sum(abs(v) for v in a)*L/10 < 10**4
    assert 4*10**4*Q('2e-14')+Q(1,E)+Q(20000,S)<Q('1e-8')
    err=Q(1,10**8)+Q(400,8*L**2)
    v=point(0);s=0
    for j in range(1,R*L+1):
        t=point(j);s+=abs(t)+abs(v);v=t
    z=1-Q(odd[-1]**2,100*R**2)
    cs=[10/pi/100**(h+1)*abs(sum(v*k**(2*h) for k,v in zip(odd,a))) for h in range(3)]
    cs.append(10/pi/100**4/z*sum(abs(v)*k**6 for k,v in zip(odd,a)))
    tail=sum(2*c/((2*h+1)*R**(2*h+1)) for h,c in enumerate(cs))
    return Q(s,E*L)+2*R*err+tail
B=norm()
print("transform L1 upper in 1e-12 units",ceiling(E*B))
assert B<Q('.7485832')
F=Q
def solve(matrix, rhs):
    m=len(rhs)
    a=[row[:]+[t] for row,t in zip(matrix,rhs)]
    for i in range(m):
        a[i]=[x/a[i][i] for x in a[i]]
        for j in range(m):
            if j!=i:a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]
def inner(x,y):return sum(a*b for a,b in zip(x,y))
B=F(1,3);V=F(1,5);t=F(1,20);u=F(1,45)
area=[B*V,t*t,V*u/2]
# profile lengths in horizontal slices are B, 2(t-h), V-9h, respectively
# vertical lengths are V, triangular peak t, triangular peak u.
cross=(2*t*V*u-(9*t+V)*u*u+6*u**3)
matrix=[[area[0]*(1+B-V),-V*area[1],-V*area[2]],
        [-V*area[1],area[1]*(1+2*t/3),cross],
        [-V*area[2],cross,area[2]*(1+F(2,3)*(V-u))]]
assert matrix==[[F(17,225),-F(1,2000),-F(1,2250)],[-F(1,2000),F(31,12000),F(23,121500)],[-F(1,2250),F(23,121500),F(151,60750)]]
co=solve(matrix,area)
scale=1-inner(co,area)
print('areas',area,'optimal indicators',co)
assert min(co)>0 and max(co)<F('1.07') and co==[F(n,255833887) for n in (229010565,273672000,248832000)]
assert scale==F(239329376,255833887)

def lower(n):
 s=0
 for i in range(n):
    t=F(1,5)+F(i,45*n)
    u=t+F(1,45*n)
    length=6*t-F(7,6)
    v=(2-9*u)/u
    assert 0<=v<1
    L=2*sum(v**(2*j+1)/(2*j+1) for j in range(32))
    s+=int(10**14*length*L/(1+L)/(45*n))
 return F(s,10**14)
m=lower(2000)
assert m==F(87767548397,10**14) and m>F('.00087767')
a0=F('.82236')
assert a0 < 1-F('1.07')/3+co[0]*(F(1,5)-F(2,10**6))
b=scale-F(3,4)*a0*a0*F('.00087767')
assert b<F('.935043')
upper=Q('.935043')*Q('.7485832')/(1-Q(3)*Q('.03129456'))
print('marked integral lower',m)
print('limsup bound in 1e-12 units',ceiling(upper*10**12))
assert upper==Q(874946851347,1132645400000)
assert Q('.772481')-upper==Q(249863,1415806750000)>0
print("exact upper comparison",upper,"positive difference",Q('.772481')-upper)
print('PASS')
