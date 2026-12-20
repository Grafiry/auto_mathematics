"""Independent rational checks for the proposed proof. Python standard library only."""
from fractions import Fraction as Q
from pathlib import Path
from math import prod
def verify(b,msg):
    if not b: raise ArithmeticError(msg)
def dec(s): return Q(str(s))
def show(label,q):
    print(f"{label} {float(q):.13g}")
def exp_bounds(x,n=100):
    x=Q(x)
    if x<0:
        a,b=exp_bounds(-x,n)
        return 1/b,1/a
    n=max(n,int(x)+2)
    term=total=Q(1)
    for j in range(1,n+1):
        term*=x/j
        total+=term
    return total,total+(term*x/(n+1))/(1-x/(n+2))
def lo(x):return exp_bounds(x)[0]
def hi(x):return exp_bounds(x)[1]
def atan1p(k):
    terms=[Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(24)]
    return sum(terms),sum(terms[:-1])
a,b=atan1p(5);c,d=atan1p(239)
pilo,pihi=16*a-4*d,16*b-4*c
verify(pilo>Q('3.1415') and pihi<Q('3.1416'),'Machin')
z3=sum(Q(1,k**3) for k in range(1,121))+Q(1,2*120**2)
z2=pihi**2/6
verify(z2<Q('1.646') and z3<Q('1.203'),'zeta')
verify(Q('.16')*z3<Q('.2') and z3/(3*pilo)<Q('.128'),'Fourier errors')
verify(hi(14)<1300000 and hi(Q('.693'))<2-1/lo(14),'overlap and radius')
verify(Q(1,2**15-1)<Q(1,128),'log H')
slack=Q(1,206)-Q(1,210)-Q('1.6')*14/2**42
verify(Q(3,8)<Q('.03')*14 and slack>0,'real count')
show('Uniform count slack after multiplying by L/H',slack)
for j in range(1000):
    a,b=Q(j,1000),Q(j+1,1000)
    verify((1+b)**2*(1-pilo**2*a*a/6+pihi**4*b**4/120)<Q('.08')*8*(2+a),'Fourier')
verify(prod(Q(8*p*p,(p-1)**3) for p in (2,3,5,7)) < 12**3 and 8*11**2<10**3,'omega')
for t,target in [(8,'.64'),(10,'.546')]:
    cb=Q('1.28')*(z3/3+12*z2*hi(-Q(t*2,3)))
    verify(cb<dec(target),'analytic row')
    show(f'Analytic Ramanujan rows at log R={t}',cb)
verify(lo(3)>20 and hi(8)<3000,'transition')
primes=[p for p in range(2,201) if all(p%i for i in range(2,p))]
phi_bound=prod(1+Q(1,p*(p-1)) for p in primes if p<=31)*Q(31,30)
verify(phi_bound<2 and hi(Q(1,31))<Q(31,30),'Euler product')
show('Bound for totient sum constant',phi_bound)
verify(pihi-4/pihi<2 and Q(1,3)+Q(1,6)/pilo*(2+Q(8,3))<1,'bilinear derivative')
verify(192*2*8*17<10**5 and 192*8**2<10**5 and 12**2*2<17**2,'bilinear cost')
verify(Q(1)+6*Q('.694')<6 and lo(Q('.694'))>2,'variation')
# T/P+2 times ((8/3+3)P/sqrt(T)+1), sqrt(T)<3P/2.
verify(2*(Q(8,3)+3+Q(3,2))<16,'derivative estimate')
verify((1+Q(1,100))*4*z2<8,'diagonal')
def E(y):return Q(1,20)/y**3+Q(3,16)/y**4
Y=lo(18)
verify(65659969<Y<=hi(18)<65659970,'floor exp(18)')
e=E(18)+1/(2*(Y-2))
verify(E(18)<Q('.000012') and 18*e/(1-e)<Q('.0002'),'Mertens')
show('Uniform Mertens cell displacement',18*e/(1-e))
delta=Q('.0000004')
lam=Q('1.00001205')
verify(Q(18)/(18-Q('.0002'))<lam and Q('.0002')/600<delta,'large log shift')
verify(1/(Y-1)<Q('1.53e-8') and (1-1/Y)**2>1-Q('3.05e-8') and
       (1-(1+Q('2e-8'))/Y)**(-1)<1+Q('1.53e-8'),'marginals')
verify(Q(1,2)*Q('.97')-Q('.694')/600>Q('.483') and Q('.966')/lam>Q('.96'),'small prime')
verify(hi(2)-1<Q('6.4') and hi(Q('.68'))<2-Q(1,2**600),'capacity reserve')
eps=hi(Q('6.4')-Q('.96')/(Q('.03')+delta))
verify(eps<Q(1,2) and 2*eps/Q('.96')+600*Q('.546')/2**600<Q('1e-8'),'small total')
verify(9*Q('.546')*hi(-15)<Q('2e-6'),'tail on 2')
sq=600*(2/(Y-1)+Q(2000,999)/2**200)
verify(sq<Q('.000020'),'repetitions')
show('Uniform square bound',sq)
verify(Q('.32')*600/(Q('.32')*600/Q('.68')+1)>Q('.67'),'block width')
K4=prod(max(1,Q(3*p,p-1)**4/p) for p in primes)
verify(K4<lo(36) and Q(600,199)**4<200,'K(D)')
t0=(Q('.5504')+Q('.564')/2)/Q('1.1')
for t in [Q('.58'),t0,Q('.90')]:
    eta=min((t-Q('.564'))/2,Q('.5504')-Q('.6')*t)
    verify(Q('1.25')*eta-Q('.75')*(1-t)<=-Q('.062'),'exponent 1')
    verify(2*eta+Q('.5')-t<=-Q('.064'),'exponent 2')
    verify(3*eta-t/2<=-Q('.064'),'exponent 3')
    verify(Q(20,600)<1-t+eta<Q('.44'),'bulk R')
V=12*600/Q('.58')*(8*hi(Q('9.002')-Q('.062')*600)+200000*hi(Q('.003')-Q('.064')*600))
verify(V<Q('.0004')**2,'bulk decay')
show('Squared error times L squared',V)
verify(Q('.67')/Q('.9')-1200*E(348)>Q('.65') and Q('.0004')<Q('.0007')*Q('.65'),'bulk multiplier')
verify(lo(Q('.694'))>2 and 1-Q('.694')-Q('.256')==Q('.05'),'last range harmonic lower')
verify(Q('18.71506')-Q('18.70848')-Q('.000020')-Q('.00000001')>Q('.0065'),'ray saving')
def hexq(s):
    f,p=s.split('p')
    a,sep,b=f.partition('.')
    return Q(int(a+b,16))*Q(2)**(int(p)-4*len(b))
path=Path('../../result')
schedule=[(path/'lower/log-range.log',14,35,128,16,24,'0.13409754')]
for title,l,h,scale,step,coarse,margin in [('local-035-180',35,180,128,32,48,'.01038636'),('local-180-200',180,200,128,16,48,'.00525102'),('bulk-200-300',200,300,64,16,48,'.00903359'),('bulk-300-450',300,450,64,24,96,'.00841959'),('bulk-450-600',450,600,64,24,160,'.02333475')]:
    schedule.append((path/'certificate/logs'/(title+'.log'),l,h,scale,step,coarse,margin))
cursor=Q(14); counted=0; mins=[]
for file,left,right,B,step,coarse,threshold in schedule:
    verify(left==cursor,'entry')
    samples=[]
    for line in file.read_text().splitlines():
        f=line.partition('#')[0].split()
        if not f:continue
        n,m,z=map(int,f[:3])
        a,b=Q(n,B),Q(m,B)
        verify(cursor==a<b<=right and m-n==step and b-a<=Q(3,8),'contiguity')
        if left==14:
            verify(z==256,'lower cutoff')
            basic,corr,reps,tail,eta,gain=map(hexq,f[3:])
            bound=b-basic-corr-reps-tail
        else:
            fine,c,pstep,mode,used=map(int,f[3:8])
            verify((fine,c,pstep,mode)==(2,coarse,2*B//3,int(left>=200)) and z==max(15*B//4,3*m//100),'finite grid')
            basic,corr,reps,rev,eta,gain=map(hexq,f[8:])
            bound=b-reps-rev
        verify(0<=eta<1 and Q(1,200)<Q(threshold)<gain<=bound,'positive confirmed margin')
        worstReal=gain*a/b-Q('1.6')*14/2**42
        verify(worstReal>Q(1,210),'local real count')
        samples.append((gain,a,b));counted+=1;cursor=b
    verify(cursor==right and len(samples)==B*(right-left)//step,'end')
    mins.append(min(samples))
    print(left,right,'rows',len(samples),'minimum',*(str(x) for x in mins[-1]))
verify(counted==2108 and cursor==600 and min(mins)[0]==Q(184753971525,35184372088832),'finite minimum')
r=Path('ray.log').read_text().splitlines()
caps=[hexq(row.partition('cap ')[2].partition(' ')[0]) for row in r if row.startswith('range')]
verify(len(caps)==4,'ray caps')
for val,s in zip(caps,['13.617417','4.127022','.753184','.087099']):verify(val<Q(s),'cap')
mass,cost,diff,peak=[hexq(v.split('=')[1]) for v in next(row for row in r if row.startswith('mass')).split()]
verify(mass>Q('18.71506') and cost<Q('18.70848') and mass-cost>=diff>Q('.006521'),'ray caps')
verify(lo((cost-sum(caps))/2)>(1+delta)/(Q('.94')-delta),'remaining logarithm')
show('Uniform ray saving after both deductions',diff-Q('2e-5')-Q('1e-8'))
print('PASS')
