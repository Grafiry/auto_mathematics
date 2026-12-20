"""Independent rational panel audit. Uses convex quadrature bounds for log.
Usage: python3 -E -B panels_check.py [panels cells].
No imports from the submitted code. Integers and Fractions only.
"""
from fractions import Fraction as R
from sys import argv
from math import ceil, floor
if not __debug__:
    raise RuntimeError("assertions required")
unit=10**17
e=R(1,10**6)
eta=e/100
one=R(1)
I=R(13,4)
E=R(19,1000)
V=R(7437,100000)
# The chord 1/2 - 2w/9 majorizes 1/(2+w) on [0,1/4]. Multiply
# by w-w^2/2+w^3/3 and integrate.
linear_upper=1+sum((-1)**(j-1)*R(1,j*4**j)*(R(1,8*(j+1))-R(1,72*(j+2))) for j in range(1,4))
assert linear_upper==1+R(1237,92160)
def logbound(x,n,low):
    # Integrate 1/t on [1,x] with n whole cells.
    # Convexity yields midpoint below and trapezoid above.
    assert x>=1
    u=x.numerator-x.denominator
    v=x.denominator
    if low:
        return R(sum(2*u*unit//(2*n*v+(2*i+1)*u) for i in range(n)),unit)
    return R(sum((u*unit*(1+(0<i<n))+n*v+i*u-1)//(n*v+i*u) for i in range(n+1)),2*unit)
def record(m,**kwargs):
    for k,d in kwargs.items():
        assert d>0,(k,d)
        m[k]=min(m.get(k,1),d)
def audit(label,theta,d,n,m):
    Bmode=(label=="B")
    T=(1/d-E)/2+e
    U=(theta-3*e)/d
    z=d*V
    v=d*T
    t0=d*U
    gaps={}
    M0=theta-2*e
    N0=d-M0
    rb=(76*(theta-e)-27-68*N0)/5
    record(gaps,
      HR_U3V=U+3*V-1,HR_Elower=E-(1-T)/3,HR_Eupper=V-E,
      HR_Vupper=R(1,4)-V,HR_TU=T-U,HR_Ulower=U-R(1,2),
      HR_Tupper=1-T,HR_positivity=2*T+E-1/d,HR_split=M0-U*d,
      rb_level=rb-14*e,rb_Nupper=R(9,100)-N0)
    main=T*logbound(1/U,4096,True)+(1-T)*logbound(1/(1-U),4096,True)
    main-=logbound(R(4,3),4096,False)+E*logbound(R(3),4096,False)
    main+=R(13373,100000)
    costs=[]
    ranges=[(t0,R(48,100),R(1),False)]
    if Bmode: ranges=[(t0,R(462,1000),R(8,3),False),(R(462,1000),R(48,100),R(4),True)]
    for l0,r0,c,square in ranges:
        rstar=(c+2)/(3*c)
        mass0=mass2=mass3=0
        for i in range(n):
            a=l0+(r0-l0)*i/n
            b=l0+(r0-l0)*(i+1)/n
            D=min((7*theta-1)/4,4*theta-1-b/2,(14*theta-2+a)/9 if square else 1)-e
            A=1-4*theta+2*D
            B=3*theta-2*D-e
            h0=D-b
            h1=D-a
            tmid=(1-theta)/2
            # Allow original panel enlargement eta at either end, and
            # subinterval width at most eta. Values hold simultaneously.
            record(gaps,Dlow=h0-eta,Dhigh=R(63,100)-D,
                Bupper=3*theta-2*D-B,Bcenter=B-tmid-eta,
                free=B-A-eta,free_ceil=1-theta-b-eta,
                lower_split=D-(b+eta)/2-eta/2-A,
                window=3*theta-2*D-A,
                sB=2*B-b-eta,twos=5*B-3*(b+eta)-2*eta,
                W=2*(a-eta)-3*B,
                Z=2*B-(b+eta)-eta-R(1,12),
                hgap=(e-3*eta)/2,prime_half=a/2-(b-B),
                z_gap=z-(h1+eta)/(2 if Bmode else I))
            if square:
                record(gaps,squaregap=3*theta-2*D-A-(h1+eta)/2)
            def credit(p):
                H=(3*theta-3*b+p)/2-e
                assert H<h1
                if square:
                    return max(0,2*H-h1)/h1**2
                y=H*I/h1
                if y<=2: return 0
                assert y<=I
                return logbound(y-1,8,True)/H
            W=2*b-3*B
            s=a-B
            def min_q(x):
                # q(t,x) affine in t. Capture its actual minimum.
                return s-(2*a-3*B)*x if 2*x<=1 else b-B-W*x
            Uprice=(1 if square else linear_upper)/h0
            mass=(b-a)*(v-(a+b)/2)
            mass0+=ceil(unit*mass*Uprice/a)
            pair=triple=0
            for j in range(m):
                l,r=rstar*j/m,rstar*(j+1)/m
                q=min_q(r)
                # q(t,x)<a/2 so q(t,x)(t-q(t,x)) >= q(a-q).
                assert 0<q<a/2
                k=Uprice-credit(q)
                assert k>=0
                pair+=ceil(unit*W*(r-l)*c*(rstar-(l+r)/2)*k/(q*(a-q)))
                if rstar==1: continue
                l,r=rstar+(1-rstar)*j/m,rstar+(1-rstar)*(j+1)/m
                q,p,p3=min_q(r),min_q((1-l)/2),min_q(1-l)
                k=Uprice-credit(p)
                assert min(s,q,p,p3)>0 and k>=0
                f=lambda x:c*(x-rstar)*(1-x)
                # Simpson is exact on quadratics.
                area=(r-l)*(f(l)+4*f((r+l)/2)+f(r))/6
                triple+=ceil(unit*W**2*area*k/(2*q*s*p3))
            mass2+=ceil(mass*pair)
            mass3+=ceil(mass*triple)
        costs+=[mass0,mass2,mass3]
    last=0
    for i in range(n):
        a=R(48,100)+(v-R(48,100))*i/n
        b=R(48,100)+(v-R(48,100))*(i+1)/n
        C=(4*theta-1-b)/2-e
        A=C/2
        record(gaps,shape_low=A-z,shape_high=2*z-A,
            shape_ceil=R(63,100)-(b+e+C),shape_left=a-e-2*C,
            shape_smooth=1-theta-b-e,shape_bal=4*theta-1-b-e-2*C)
        G=5*A*A/2-2*A*z+z*z/2-A*A*logbound(A/z,64,False)
        assert G>0
        last+=ceil(unit*(b-a)*(v-(a+b)/2)/(2*G))
    costs.append(last)
    lower=floor(unit*main)
    print(label, 'grid', n,m, 'upper costs in 1e-17 units',*costs,flush=True)
    print('lower',lower,'upper',sum(costs),'gap',lower-sum(costs),flush=True)
    print('strict margins rounded down in 1e-12 units',sorted((floor(10**12*w),k) for k,w in gaps.items()),flush=True)
    assert lower-sum(costs)>(300 if Bmode else 600)*unit//10**6
if __name__=='__main__':
    dims=list(map(int,argv[1:])) or [1300,176]
    audit('B',R('0.4345'),R('0.52304'),*dims)
    audit('A',R('0.4348'),R('0.52368'),*dims)
