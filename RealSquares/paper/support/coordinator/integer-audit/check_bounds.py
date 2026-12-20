"""Small exact cross-checks for the auxiliary integer calculation.

Use plain Python 3.9+. All inequalities use unbounded integers or Fraction.
No solver or numerical libraries are imported. The script never writes data.
With --logs, also check *complete* ray and finite logs for coverage and arithmetic.
Use --data DIRECTORY to override the default integer-audit directory.
"""
import argparse
import re
from fractions import Fraction as Q
from math import factorial, isqrt, prod
from pathlib import Path

DIR = Path(__file__).resolve().parent
S = 2**48
U = 2**256
SCHEDULE = [(14,35,128,16,24), (35,180,128,32,48), (180,200,128,16,48),
            (200,300,64,16,48), (300,450,64,24,96), (450,600,64,24,160)]


def need(test, label):
    if not test:
        raise ArithmeticError(label)


def ceil(q):
    return -((-q.numerator) // q.denominator)


def floor(q):
    return q.numerator // q.denominator


def taylor(t, degree):
    """Positive truncation for exp(t), Horner form."""
    t = Q(t)
    need(t >= 0, 'Taylor sign')
    a = 1
    for k in range(degree, 0, -1):
        a = 1 + a * t / k
    return a


def small_exp(x, degree=32):
    x = Q(x)
    need(0 <= x <= 1, 'Taylor domain')
    a = taylor(x, degree)
    return a, a + 2 * x**(degree+1) / factorial(degree+1)


ELO, EHI = small_exp(1, 48)


def el(x):
    n, t = divmod(Q(x), 1)
    need(n >= 0, 'positive exponent')
    return ELO**n * taylor(t, 16)


def eh(x):
    n, t = divmod(Q(x), 1)
    need(n >= 0, 'positive exponent')
    return EHI**n * small_exp(t, 16)[1]


def gamma_check():
    # Chord minus integral on [k,k+1] for 1/t is the integral over
    # 0<s<1 of s(1-s)/(k(k+1)(k+s)). It lies between 1±1/(2k+1)
    # times (k^-2-(k+1)^-2)/12. Sum over all k >= m.
    log2l = sum(Q(2,(2*k+1)*3**(2*k+1)) for k in range(32))
    log2h = log2l + Q(3,3**65)
    need(Q('.693') < log2l < log2h < Q('.69314718056'), 'log 2')
    m = 4096
    h = sum(Q(1,j) for j in range(1,m+1))
    d = Q(1,12*m*m)
    mid = h-Q(1,2*m)+d
    gl = mid-12*log2h-d/(2*m+1)
    gh = mid-12*log2l+d/(2*m+1)
    gl = Q(floor(10**15*gl),10**15)
    gh = Q(ceil(10**15*gh),10**15)
    need(gh > gl and Q('.56145948356') < 1/eh(gh) < 1/el(gl) < Q('.56145948358'), 'Euler bounds')
    print("Independent Euler and logarithm brackets passed.")


def split_check():
    # x rho(x) = integral_{x-1}^x rho. Use a right Riemann sum,
    # moving the last, unknown term to the left.
    n, g = 32, 64
    r = [Q(1)] * (n+1)
    for k in range(n+1, 8*n+1):
        r.append(sum(r[k-n+1:k])/(k-1))
    tail = [Q(0)] * len(r)
    for k in range(len(r)-2, -1, -1):
        tail[k] = tail[k+1] + r[k+1]/n
    t = Q('1.12')  # < 2 exp(-gamma)
    beta = Q('.999999')
    minimum = 2
    for i in range(5*g):
        v = Q(i,g)
        x = v + Q('.34')
        a = Q('.546') / el(3*x)
        capacity = 1/(1+a)
        if x >= Q('.694'):   # log 2 < .694
            capacity += 1/(1+8*a)
        k = ceil(n*(v+Q(1,g))/t)
        need(k < len(tail), 'tail support')
        # F(T3,v) = 2 - T3 integral_{v/T3}^infinity rho
        target = beta*(2-t*tail[k])
        minimum = min(minimum, capacity-target)
    need(minimum > Q('.0004'), 'odd split on [0,5]')
    need(9*Q('.546')/el(15) < 2*(1-beta), 'odd split at infinity')
    print("The two capacities beat beta F(T3,v) by > 0.0004 on [0,5], and suffice for v >= 5.")


def prime_list(stop):
    ps = []
    for p in range(2,stop+1):
        if all(p%q for q in ps if q*q <= p):
            ps.append(p)
    return ps


PRIMES = prime_list(1300)


def constants():
    need(EHI < Q(68,25) and Q(68,25)**14 < 1300000, 'direct overlap')
    need(eh('.693') < 2-Q(1,2**14), 'local radius')
    need(ELO**18 > 65659969 and EHI**18 < 65659970, 'e^18')
    need(ELO**3 > 20 and EHI**8 < 3000, 'row overlap')
    need(1+Q(1,2**14-1) < el('.001'), 'log H bound')
    need(eh('.68') < 2*Q('.999'), 'local slack')
    need(1-Q(1,2**15) > Q('.999'), 'H/N')
    need(el('.001')*(1-Q(1,2**15)) > 1, 'strict log H bound')
    # Euler product, elementary zeta upper bounds, pi via Machin.
    def atan_bounds(b):
        z = sum(Q((-1)**k,(2*k+1)*b**(2*k+1)) for k in range(8))
        return z, z+Q(1,17*b**17)
    a,b = atan_bounds(5)
    c,d = atan_bounds(239)
    pilo, pihi = 16*a-4*d, 16*b-4*c
    need(Q('3.14159') < pilo < pihi < Q('3.14160'), 'pi')
    need(Q('9.86') < pilo**2 and pihi**4 < Q('97.5'), 'pi powers')
    need(pihi**2/6 < Q('1.646') and 1/(6*pilo)<Q('.08'), 'zeta(2), Fourier bound')
    need(sum(Q(1,k**3) for k in range(1,33))+Q(1,2*32**2)<Q('1.203'), 'zeta(3)')
    need(Q('1.203')/(3*pilo)<Q('.128'), 'last local range')
    need(1-Q('.69314718056')-Q('.256') > Q('.05'), 'harmonic margin')
    need(prod(1+Q(1,p*(p-1)) for p in PRIMES if p <= 31)*Q(31,30)<2, 'Euler product')
    need(eh(Q(1,31))<Q(31,30), 'Euler tail')
    need(prod(Q(8*p*p,(p-1)**3) for p in (2,3,5,7)) < 12**3 and 8*11**2 < 10**3, 'local multiplier')
    for x,tgt in [(8,'0.64'),(10,'0.546')]:
        need(Q('1.28')*(Q('1.203')/3+12*Q('1.646')/el(Q(2*x,3))) < Q(tgt), 'row large R')
    def ax(y):
        return Q(1,20*y**3)+Q(3,16*y**4)
    err = ax(18)
    need(err < Q('.000012') and 18*err/(1-err)<Q('.00021'), 'Axler at 18')
    err += Q(1,2*(65659969-2))
    need(18*err/(1-err)<Q('.0002'), 'Euler cells')
    lam = Q('1.00001205')
    need(lam*(18-Q('.0002')) > 18, 'asymptotic lambda')
    need(Q('.0002')/600<Q('.0000004'), 'cell shift')
    q = 65659969
    need(Q(1,q-1)<Q('1.53e-8') and (1-Q(1,q))**2>1-Q('3.05e-8'), 'marginals')
    need((1-(1+Q('2e-8'))/q)*(1+Q('1.53e-8'))>1, 'diagonal allowance')
    # For q <= exp(L), Tq/L <= 1+delta.
    need((1+Q('4e-7'))/(q-1) < Q('4e-7'), 'cell width')
    L=600
    t=Q('.0300004')
    need(2*L*(1/(el(18)-1)+1/(Q('.999')*el(200)))<Q('.000020'), 'large square debit')
    need(Q('.56145948356')/t>Q('18.71506'), 'small prime credit')
    need(eh(2)-1 < Q('6.4') and Q('.966')/lam > Q('.96'), 'Poisson constants')
    need(Q('.485')*L-Q('.694')>Q('.483')*L, 'small prime support')
    need(el(Q('.96')/t-Q('6.4'))>2, 'small prime geometric ratio')
    odd = 2*Q('.56145948358')/Q('.96')/el(Q('.96')/t-Q('6.4'))
    first = Q('.546')*L/(2*Q('.999')*el(600))
    need(odd+first < Q('1e-8'), 'small prime debit')
    # The fourth powers remove all radicals in K.
    def factor4(p):
        return Q(81*p**3,(p-1)**4)
    need(factor4(200)<1 and prod(max(1,factor4(p)) for p in PRIMES if p<=200) < el(36), 'K(D)')
    need(Q('.32')*L/(Q('.32')*L/Q('.68')+1)>Q('.67'), 'bulk widths')
    for x in [Q('.58'),Q(2081,2750),Q('.90')]:
        eta=min((x-Q('.564'))/2, Q('.5504')-Q('.6')*x)
        need(1-x+eta==min(Q('.718')-x/2,Q('1.5504')-Q('1.6')*x), 'radius branches')
        need(10 < L*(1-x+eta)/2 < Q('.22')*L, 'radii')
        need(Q('1.25')*eta-Q('.75')*(1-x) <= -Q('.062'), 'bulk exponent 1')
        need(2*eta+Q('.5')-x<=-Q('.064'), 'bulk exponent 2')
        need(3*eta-x/2 <= -Q('.064'), 'bulk exponent 3')
    v=12*L/Q('.58')*(8/el(Q('.062')*L-Q('9.002')) + 200000/el(Q('.064')*L-Q('.003')))
    need(v<Q('.0004')**2, 'bulk remainder')
    need(Q('.67')/Q('.9')-2*L*ax(348)>Q('.65'), 'bulk reciprocal mass')
    need(Q('.0004')/Q('.65') < Q('.0007'), 'bulk inflation')
    print("Auxiliary scalar inequalities, including K, row constants and bulk error, passed.")


class ExpBounds:
    """exp(i/(2b)) from square roots of an independent rational enclosure for e."""
    def __init__(self,b):
        self.n=2*b
        need(self.n & (self.n-1) == 0, 'dyadic')
        l,h = floor(ELO*U),ceil(EHI*U)
        self.whole = self.powers(l,h,603)
        for _ in range(self.n.bit_length()-1):
            l,h = isqrt(l*U),isqrt(h*U)+1
        self.part = self.powers(l,h,self.n)

    @staticmethod
    def powers(l,h,n):
        out=[(U,U)]
        for _ in range(n):
            a,b=out[-1]
            out.append((a*l//U,(b*h+U-1)//U))
        return out

    def bounds(self,i):
        need(i>=0, 'negative index')
        a,b=divmod(i,self.n)
        l,h = self.whole[a]
        x,y = self.part[b]
        return l*x//U,(h*y+U-1)//U


def table_check(b):
    x = ExpBounds(b)
    lines = (DIR/('table%d.txt'%b)).read_text().splitlines()
    need(len(lines)==80*b+4 and all(re.fullmatch('[0-9 ]+',line) for line in lines), 'table format')
    def nums(line):
        return list(map(int,line.split()))
    bb, log100k = nums(lines[0])
    need(bb==b and 0<log100k<24*b and x.bounds(log100k)[0]>=100000*U, '100k')
    cutoffs = nums(lines[1])
    need(len(cutoffs)==18*b+1 and cutoffs[-1]==65659969, 'cutoff count')
    for i,q in enumerate(cutoffs):
        l,h=x.bounds(2*i)
        need(q*U<=l and h<(q+1)*U, ('cutoff',b,i))
    elow,ehigh = S,S
    for i,line in enumerate(lines[2:-1]):
        a,c=nums(line)
        l,h=x.bounds(i)
        need(0<=a<=elow and 1<=c<=ehigh and a*h<=S*U<=c*l, ('exp',b,i))
        elow,ehigh=a,c
    need((elow,ehigh)==(0,1), 'exp saturation')
    ceilings=nums(lines[-1])
    need(len(ceilings)==301*b+1, 'K length')
    j,pnum,num,den=0,1,8,1
    for r,k in enumerate(ceilings):
        _,upper=x.bounds(4*r)
        while pnum*PRIMES[j]*U<=upper:
            p=PRIMES[j]
            j+=1
            pnum*=p
            num*=3*p
            den*=p-1
        need(0<=k<=603*2*b and x.bounds(k)[0]*den>=U*num, ('primorial',b,r))
    print(f"B={b} checked {len(cutoffs)} prime cutoffs, {80*b+1} exp pairs, {len(ceilings)} K ceilings and log(100000).")


def schedule_check():
    text=(DIR/'reproduce.sh').read_text()
    rows = [tuple(map(int,row.split())) for row in re.findall("'([0-9 ]+)'",text)]
    need(rows==SCHEDULE,'schedule')
    end=14
    total=0
    for a,b,B,step,coarse in rows:
        need(a==end and (b-a)*B%step==0 and Q(step,B)<=Q(3,8), 'schedule gaps')
        need(coarse%2==0 and 302*B//coarse+20<=1631,'matrix size')
        log2floor=693*B//1000
        # For the p term the greatest possible upper log is e+2,
        # the least possible is ceil(B log 2), at least log2floor+1.
        for l in range(a*B,b*B,step):
            e=l+step
            stop=b*B//2+B
            rmax=(l+log2floor-(log2floor+1))//2
            need(l+log2floor>=e+2 and 2*rmax<e and rmax<stop<=301*B,'p radius')
            threshold=45 if b<=35 else 22
            pmax=(threshold*e-1)//100+3
            need(l+log2floor>=2*pmax,'prime square radius')
            need(2*l-2-(4*e+2)//3>=0,'power tail argument')
            need(rmax+4<601*B and rmax//coarse<302*B//coarse+20,'Gram coverage')
            if a>=200:
                need(96*e//100<l-1 and (l-2)//2<=stop, 'common radius search')
        total+=(b-a)*B//step
        end=b
    need(total==2108 and end==600, 'coverage')
    need(6*(65+Q(4*1631,S))*151<59000, 'unrounded residual safety')
    need(59000*S+301*128+4<2**64, 'residual safety')
    need(Q('0.005')/Q('1.05')==Q(1,210),'claimed count')
    print("The requested loop partitions [14,600] into 2,108 closed panels.")


def log_check():
    for a,b,B,step,coarse in SCHEDULE:
        rows=(DIR/'logs'/f'slabs-{a}-{b}.txt').read_text().splitlines()
        n=(b-a)*B//step
        need(len(rows)==n+1, ('incomplete',a,b))
        minimum=S*100
        for i,line in enumerate(rows[:-1]):
            l,e,B1,cut,changes,price,sq,tail,gain=map(int,line.split())
            need(B1==B and l==a*B+i*step and e==l+step,'coverage')
            need(cut==(2*B if b<=35 else max(15*B//4,3*e//100)), 'cutoff')
            need(0<=changes and (a>=200 or changes==0), 'switch')
            need(min(price,sq,tail)>0 and gain==e*(S//B)-price-sq-tail and 200*gain>S,'subtraction')
            minimum=min(minimum,gain)
        m=re.fullmatch(r'# (\d+) slabs, minimum (\d+)/(\d+), eta (\d+)/(\d+) PASS',rows[-1])
        need(m and tuple(map(int,m.groups()[:3]))==(n,minimum,S) and int(m[4])<S==int(m[5]), 'summary')
        print(f'{a}..{b} minimum {minimum}/{S}.')
    lines=(DIR/'logs'/'ray-fixed.txt').read_text().splitlines()
    need(len(lines)==8 and lines[-1]=='PASS','ray log format')
    E=ceil(S*Q('4.01e-7'))
    def logupper(l,h):
        t=ceil(S*Q(h-l,h+l))
        a=ceil(Q(t*t,S))
        v=t
        s=0
        for i in range(1,34,2):
            s+=ceil(Q(v,i))
            v=ceil(Q(a*v,S))
        return 2*(s+v)
    marked=2*logupper(94*S//100-E,S+E)
    for line,(a,b) in zip(lines[2:6],[(3,12),(12,58),(58,90),(90,94)]):
        left,right,n,cost,eta=map(int,re.findall(r'\d+',line))
        l=a*S//100-E
        h=ceil(Q(b*S,100))+E
        j=0
        while l<h:
            l=min(l+l//9000,h)
            j+=1
        need((left,right,n)==(a,b,j) and cost>0 and 0<=eta<S, 'ray partitions')
        marked+=cost
    scale,base,total,gain=map(int,re.findall(r'\d+',lines[6]))
    need(scale==S and total==marked and gain==base-total and 1000*gain>6*S,'ray subtraction')
    need(base==floor(Q(S*floor(S*Q('.56145948356')),ceil(S*Q('.03'))+E)),'base')
    need(Q(gain,S)-Q('.00002001') > Q('.005'),'count')
    print(f'Raw ray gain {gain}/{S}, after both corrections > 0.005.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data',type=Path,default=DIR)
    parser.add_argument('--logs',action='store_true')
    args=parser.parse_args()
    DIR=args.data
    gamma_check()
    split_check()
    constants()
    for b in (64,128):
        table_check(b)
    schedule_check()
    if args.logs:
        log_check()
    print('PASS')
