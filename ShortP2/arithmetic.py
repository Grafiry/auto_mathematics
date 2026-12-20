"""Signed complementary charges and a Selberg-square option, all comparisons rational."""
from fractions import Fraction as Q
from math import ceil
import sys
if not __debug__:raise RuntimeError("assertions are required")

theta=Q('0.4345')
d=Q('0.52304')
E=Q('.019')
V=Q('.07437')
z=d*V
T=(1/d-E)/2+Q('0.000001')
U=(theta-Q('0.000003'))/d
v=d*T
start=d*U
pivot=Q('.462')
split=Q('.48')
eps=Q('0.000001')
s=Q(13,4)
scale=10**14
extra=sum(((-1)**(i+j+1))*Q(1,2**(j+1)*i*(i+j+1)*4**(i+j+1)) for i in range(1,4) for j in range(3))
assert 0<extra<Q(1,64)

def loglo(x,j=50):
    assert 1<=x<=7
    r=(x-1)/(x+1)
    return 2*sum((r**(2*i+1)/(2*i+1) for i in range(j)),Q(0))
def loghi(x,j=50):
    r=(x-1)/(x+1)
    return loglo(x,j)+2*r**(2*j+1)/((2*j+1)*(1-r*r))

def logweak(u):
    # Lower bound for log(u−1), 2 ≤ u ≤ 13/4.
    assert 2<=u<=s
    t=(u-2)/u
    y=t*t
    return 2*t*(1+y*(Q(1,3)+y*(Q(1,5)+y/7)))


def estimate(a,b,m,sq):
    D=min(7*theta/4-Q(1,4),4*theta-1-b/2)-eps
    if sq:D=min(D,(14*theta-2+a)/9-eps)
    B=3*theta-2*D-eps
    assert D>b and D<4*theta-1-b/2
    assert B>(1-theta)/2 and 3*theta-2*D>B>b/2
    assert 2*B>b and 5*B>3*b
    assert 2*a>3*B and b<1-theta and 2*B-b>Q(1,12)
    assert 0<(D-a)/2<z
    if sq:assert (D-a)/2<7*theta-1-4*D
    h0=D-b
    h1=D-a
    width0=2*a-3*B;width1=2*b-3*B
    straight=Q(1) if sq else 1+extra
    base=straight/h0
    # Affine clipped weight, k*(t*-t)_+ on single excess.
    k=Q(4) if sq else Q(8,3)
    middle=(k+2)/(3*k)
    def credit(q):
        h=(3*theta-3*b+q)/2-eps
        assert h<h1
        if sq:
            ans=max(0,2*h/h1-1)/h1
        elif s*h>2*h1:
            ans=logweak(s*h/h1)/h
        else:ans=0
        assert 0<=ans<=base
        return ans
    pairs=trip=0
    for i in range(m):
        lo=middle*i/m
        hi=middle*(i+1)/m
        q=a-B-width1*hi
        r=B+width0*lo
        assert q>0 and r>0
        mass=k*(hi-lo)*(middle-(hi+lo)/2)
        pairs+=ceil(scale*width1*mass*(base-credit(q))/(q*r))
        lo=middle+(1-middle)*i/m
        hi=middle+(1-middle)*(i+1)/m
        q=a-B-width1*hi
        p=a-B-width1*(1-lo)/2
        r=a-B-width1*(1-lo)
        assert min(q,p,r)>0
        def integral(w):
            return (1-middle)*w*w/2-w**3/3
        mass=k*(integral(hi-middle)-integral(lo-middle))
        assert mass>0
        trip+=ceil(scale*width1**2*mass*(base-credit(p))/(2*q*(a-B)*r))
    f=(b-a)*(v-(a+b)/2)
    return (ceil(f*base*scale/a),ceil(f*pairs),ceil(f*trip))
def shape(a,b):
    C=(4*theta-1-b)/2-eps
    A=C/2
    assert C>0 and z<A<2*z and 2*C<a and b<1-theta and b+eps+C<Q('.63')
    G=A*A-(A*A*loghi(A/z,10)-Q(3,2)*A*A+2*A*z-z*z/2)
    assert G>0
    return ceil((b-a)*(v-(a+b)/2)*scale/(2*G))
def audit(n,m):
    assert Q('.434')<theta<Q(101,232)
    assert 144*theta-27-68*d==Q('.00128')
    assert Q('.83071')<U<Q('.83072') and Q('.94645')<T<Q('.94646')
    assert U+3*V>Q('1.0538') and E>=(1-T)/3
    assert Q('.434497')==start and Q('.49503164304')==v and z==Q('.0388984848')
    assert 144*theta-27-68*d>=Q('.00072')
    assert E>=(1-T)/3 and E<V<=Q(1,4) and Q(1,2)<U<T<1
    assert U+3*V>1 and 2*T+E>1/d
    assert (theta-Q('.000002'))>U*d
    assert z<start<pivot<split<v
    main=T*loglo(1/U)+(1-T)*loglo(1/(1-U))-loghi(Q(4,3))-E*loghi(Q(3,1))+Q('.13373')
    print('exponents in 1e-12 units U,V,E,T,z,v, down')
    print(*(x*10**12//1 for x in (U,V,E,T,z,v)),flush=True)
    print('panels',n,'x',m,'main lower x 1e14',main*scale//1,flush=True)
    tot=0; summary=[]
    for side,(left,right) in enumerate(((start,pivot),(pivot,split))):
        res=[0,0,0]
        for i in range(n):
            l=left+(right-left)*i/n;h=left+(right-left)*(i+1)/n
            res=[x+y for x,y in zip(res,estimate(l,h,m,side>0))]
        print('side',side,'prime, excess pair, excess triple',*res,flush=True)
        tot+=sum(res);summary.append(res)
    top=sum(shape(split+(v-split)*i/n,split+(v-split)*(i+1)/n) for i in range(n))
    tot+=top
    print('shaped',top,'total',tot)
    print('margin',main*scale//1-tot,flush=True)
    assert main*scale//1>tot+scale//3000
    if n==750 and m==128:
        assert main*scale//1==9582389789272
        assert summary==[[4699549972419,266720321412,5350261844],[2954512183091,161373839314,5941547517]]
        assert top==1452275112986 and tot==9545723238583
    print("PASS")
if __name__=='__main__':audit(*([int(p) for p in sys.argv[1:]] or [750,128]))
