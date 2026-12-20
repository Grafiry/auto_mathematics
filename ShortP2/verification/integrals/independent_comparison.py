"""Integer/rational verification independent of the submitted Python program.
A different mesh, the cruder 1/64 upper error on range I, a different
truncation for f and endpoint minimization of the actual affine coordinates.
Run python3 -E -B independent_comparison.py from this directory.
"""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys
assert __debug__
D,th,V,E=F(52304,100000),F(4345,10000),F(7437,100000),F(19,1000)
e=F(1,10**6); z=D*V; v=(1-D*E)/2+D*e
T,U=v/D,(th-3*e)/D
quarter=F(1,4)
L=2**42
def logbounds(x,n=62):
    assert x>=1
    y=(x-1)/(x+1)
    # atanh series with powers computed recurrently.
    r=y;sm=F()
    for j in range(1,2*n,2):
        sm+=r/j
        r*=y*y
    return 2*sm,2*(sm+r/((2*n+1)*(1-y*y)))
def lng(x,hi=False,n=62):return logbounds(x,n)[int(hi)]
L0=(1-E)*lng((1-V)*4/3)-E*lng(quarter/V,True)
assert L0>F('0.1833679966')
last=Path('independent_integrals.log').read_text().splitlines()[-1]
assert last.startswith('total loss ')
loss=F(last.split()[2]+'/'+last.split()[-1])
print('HR lower times 10^13, floored', (L0-loss)*10**13//1)
assert L0-loss>F('0.13373')
# Deliberately use just 0.13373 as the input.
main=T*lng(1/U)+(1-T)*lng(1/(1-U))-lng(F(4,3),True)-E*lng(F(3),True)+F('0.13373')
# Exact check of the upper correction lemma.
coef=[F(0) for i in range(6)]
for j,b in enumerate((F(),F(1),-F(1,2),F(1,3))):
    for k,w in enumerate((F(1,2),-F(1,4),F(1,8))):
        coef[j+k]+=b*w
err=sum(q*quarter**(k+1)/(k+1) for k,q in enumerate(coef))
assert 0<err<F(1,64)
print('main * 2^42, floored', main*L//1)
mins={}
def margin(name,x):
    assert x>0,(name,x)
    mins[name]=min(mins.get(name,x),x)
def margin_checks(a,b,d,B,ii):
    # Treat arbitrary subintervals of length <=Delta inside a
    # Delta-enlargement of the original panel. All margins are explicit.
    delta=F(1,10**9); a-=delta; b+=delta
    A=1-4*th+2*d
    margin('h',d-b)
    margin('rho<z',z-(d-a)/2)
    margin('s positive',a-B)
    margin('2Z>s',5*B-3*b-2*delta)
    margin('Z>1/12',2*B-b-delta-F(1,12))
    margin('W>0',2*a-3*B)
    margin('s<B',2*B-b)
    margin('t-p>mid',B-delta-(1-th)/2)
    margin('unrestricted n',B-delta-A)
    margin('first group upper',3*th-2*d-B)
    margin('first group reaches A',d-b/2-delta/2-A)
    margin('h minus holds',e/2-3*delta/2)
    margin('total exponent',F(63,100)-d)
    if ii:margin('equal half step',7*th-1-4*d-(d-a)/2)
def cost(a,b,ii,m):
    # h* is D_*, not the lower level.
    hstar=min((7*th-1)/4,4*th-1-b/2, (14*th-2+a)/9 if ii else F(10))-e
    B=3*th-2*hstar-e
    margin_checks(a,b,hstar,B,ii)
    W=2*b-3*B
    up=(F(1) if ii else F(65,64))/(hstar-b)
    big=hstar-a
    def net(p):
        hw=(3*(th-b)+p)/2-e
        if ii:
            take=max(F(),(2*hw-big)/(big*big))
        else:
            ss=13*hw/(4*big)
            assert ss<=F(13,4)
            take=lng(ss-1,n=3)/hw if ss>2 else F()
        assert 0<=take<=up
        return up-take
    def q(x):  # min q_t(x) at t=a or b since affine.
        t=b if 2*x>1 else a
        return (1-2*x)*t+(3*x-1)*B
    def other(x):
        return B+(2*a-3*B)*x
    c=F(4) if ii else F(8,3)
    star=F(1,3)+2/(3*c)
    pair=triple=0
    for j in range(m):
        x0=star*j/m;x1=x0+star/m
        mass=c*((star-x0)**2-(star-x1)**2)/2
        lo=q(x1)
        assert lo>0 and other(x0)>0
        pair+=ceil(L*mass*W*net(lo)/(lo*other(x0)))
        y0=star+(1-star)*j/m
        y1=y0+(1-star)/m
        # Integrate in the reflected coordinate R=1-y.
        mass=c*((1-star)*((1-y0)**2-(1-y1)**2)/2-((1-y0)**3-(1-y1)**3)/3)
        den=q(y1)*(a-B)*q(1-y0)
        assert den>0 and mass>0
        triple+=ceil(L*mass*W**2*net(other(y0)/2)/(2*den))
    return [L*up/a,pair,triple]
def uppercost(a,b):
    C=(4*th-1-b)/2-e
    A=C/2
    margin('A-z',A-z)
    margin('2z-A',2*z-A)
    margin('l<k',a-e-2*C)
    margin('shaped D',F(63,100)-b-e-C)
    margin('smooth upper',1-th-b-e)
    # Excluded area = integral_z^A (A-p)^2/p dp.
    excl=A*A*lng(A/z,True,n=12)-2*A*(A-z)+(A*A-z*z)/2
    assert 0<excl<A*A
    return [L/(2*(A*A-excl))]
def run(n,m):
    cuts=(th-3*e,F(462,1000),F(48,100),v)
    total=0
    for zone,(a0,b0) in enumerate(zip(cuts,cuts[1:])):
        terms=[0]*(1 if zone==2 else 3)
        step=(b0-a0)/n
        for j in range(n):
            a=a0+step*j;b=a+step
            amount=((v-a)**2-(v-b)**2)/2
            prices=uppercost(a,b) if zone==2 else cost(a,b,bool(zone),m)
            for i,price in enumerate(prices):terms[i]+=ceil(price*amount)
        print('zone',zone+1,'upper costs * 2^42',terms,flush=True)
        total+=sum(terms)
    print('N,M',n,m,'upper total * 2^42',total,'lower margin * 2^42',main*L//1-total)
    print('floored margin * 10^10',((main*L//1-total)*10**10)//L)
    print('minimum slacks, floored in 10^-12 units')
    for k in sorted(mins):print(k,mins[k]*10**12//1)
    assert main*L//1>total
if __name__=='__main__':
    run(*([int(k) for k in sys.argv[1:]] or [401,64]))
