"""Check exponent identities as affine forms over Q. Test each branch at an
affine basis (not a numerical approximation over a grid)."""
from fractions import Fraction as Q
def affines(n):
    return [[Q(i==j) for i in range(n)] for j in range(-1,n)]
for t,b,D,g,s,q in affines(6):
    # D = Delta, s = sigma, q = exponent of the shift length.
    a=t-D
    h=a+b-t
    c=2*b-g
    k=h+b-g-s
    f=1+k-a-c
    l=f-a
    E0=2*b+(1-3*t)/2
    assert f==1-t-s and l==1-2*t+D-s
    assert c+2*h+f/2-a-2*b==E0-D-g-s/2
    assert f-3*k==1-t-6*b+3*D+3*g+2*s
    assert f-k-c-l==t-4*b+2*g+s
    assert 8*b-t-Q(54,5)*E0==(76*t-27-68*b)/5
    for first in (False,True):
        # first means Delta>=g
        z=D-g if first else Q()
        w=Q() if first else g-D
        E=c+l+k+w-f/2-2*b
        assert E==E0-g-(g if first else D)-3*s/2
        # Expression in the off-diagonal bound for (X^E Z)^8
        bad=8*E-3*z+f+Q(7,5)*q-3*k-c-l
        rhs=8*b-t-2*D-4*g-3*s+3*z
        assert bad==8*E+Q(7,5)*q-rhs
        assert bad==8*E0+Q(7,5)*q-8*b+t-9*s-(D+9*g if first else 6*D+4*g)
        # first gives 2D-4g-3(D-g)-8g=-D-9g
for t,d,u in affines(3):
    b=d-t
    P=1+b-d
    R=d-u+b
    first=2*b-R/2
    second=first+P/2-u
    assert first==(u+2*d-3*t)/2
    assert second==(1-4*t+2*d-u)/2
    assert 2*b+P-2*u-R/2+(u-P/2)==second
    assert R-P==2*d-u-1
print('all affine power identities pass')
lo=Q('.434');hi=Q('.436');B=Q('.09')
E0=2*B+(1-3*lo)/2
xi=Q('.0001')
assert E0==Q('.029')
klo=3*lo-1-2*B-2*xi
assert klo>Q('.121')
assert 1-2*hi-2*(E0+xi)>Q('.068')
assert (2*E0+Q('.001'))*2<klo
assert 1-hi-6*B>Q('.02') and lo-4*B>Q('.07')
assert 1-hi-2*B>Q('.38')
print('universal hard-block margins pass')
delta=Q('.000002'); nu=delta/2; zeta=Q('.00001')
for theta,safety in ((Q('.43535'),Q('.00072')),(Q('.43401'),Q('.00072')),(Q('.4345'),Q('.00128'))):
    d=(144*theta-27-safety)/68
    B=d-theta+delta
    t=theta-nu
    assert B<Q('.09') and t>lo
    m0=(76*t-27-68*B)/5
    inside=min(zeta/2,(m0-7*zeta/5)/8)
    raw=min(inside/2,Q('.0000001')/2,delta/4,nu/2)
    assert raw>Q('3e-8') and min(raw-Q('1e-8'),Q('1e-8'),theta-B)>Q('1e-9')
    print('theta',theta,'d',d,'m0',m0,'raw unrestricted saving before epsilon',raw)
