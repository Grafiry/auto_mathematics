"""Independent rational checks for recorded slabs, scalar bounds and transitions.
This script audits outputs. It does not regenerate the Gram or integration tables.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import prod
from re import findall

def check(expr):
    if not expr:
        raise ArithmeticError("failed")

def hx(text):
    a,pow2=text.lower().split("p")
    mantissa,_,fraction=a.partition(".")
    return Q(int(mantissa+fraction,16))*Q(2)**(int(pow2)-4*len(fraction))

def exp_bounds(x,k=100):
    x=Q(x)
    if x<0:
        a,b=exp_bounds(-x,k)
        return 1/b,1/a
    if x>8:
        a,b=exp_bounds(x/8,k)
        return a**8,b**8
    term=total=Q(1)
    for j in range(1,k+1):
        term*=x/j
        total+=term
    return total,total+term*x/(k+1)/(1-x/(k+2))

def log_bounds(z,k=40):
    z=Q(z)
    t=(z-1)/(z+1)
    check(0<=t<1)
    a=sum(2*t**(2*i+1)/(2*i+1) for i in range(k))
    return a,a+2*t**(2*k+1)/(2*k+1)/(1-t*t)

def el(x):return exp_bounds(x)[0]
def eh(x):return exp_bounds(x)[1]
def lh(x):return log_bounds(x)[1]
def E(y):return 1/(20*Q(y)**3)+3/(16*Q(y)**4)

check(eh(14)<1_300_000)
check(eh(".693")<2-Q(1,2**14))
check(Q(1,2**15-1)<Q(1,128))
check(Q(".005")/Q("1.03")-Q("1.6")*14/2**42>Q(1,210))
check(Q(3,8)<14*Q(".03"))
check(sum(Q(1,k**3) for k in range(1,101))+Q(1,20000)<Q("1.203"))
check(Q(".16")*Q("1.203")<Q(".2"))
print("Real weight, count, finite cutoff and radius inequalities pass.")

# Absolute errors and endpoints for the logarithmic prime grids.
check(65659969<el(18)<eh(18)<65659970)
check(E(18)<Q(".000012"))
e=E(18)+1/(2*(el(18)-2))
check(18*e/(1-e)<Q(".0002"))
check(18/(18-Q(".0002"))<Q("1.00001205"))
check(Q(".0002")/600<Q("4e-7"))
check(1/(el(18)-1)<Q("1.53e-8"))
check((1-eh(-18))**2>1-Q("3.05e-8"))
check(1/(1-(1+Q("2e-8"))*eh(-18))<1+Q("1.53e-8"))
check(2*(lh(2)+200*E(100))<3)
check(Q(".67")-1200*E(348)>Q(".65"))
check(600*(2/(el(18)-1)+2*eh(-200)/Q(".999"))<Q(".000020"))
check(Q(".96")/(Q(".03")+Q("4e-7"))-Q("6.4")>25)
check(Q("2.1")*eh(-25)+eh(-100)<Q("1e-8"))
check(9*Q(".546")*eh(-15)<Q("2e-6"))
check(lh(2)<Q(".694"))
check(prod(1+Q(1,p*(p-1)) for p in (2,3,5,7,11,13,17,19,23,29,31))*Q(31,30)<2)
check(prod(8*Q(p*p,(p-1)**3) for p in (2,3,5,7))<12**3)
check(8*11**2<10**3)
for t in [Q(".58"),Q(".8324")/Q("1.1"),Q(".90")]:
    a=min((t-Q(".564"))/2,Q(".5504")-Q(".6")*t)
    d=1-t+a
    check(Q("1.25")*a-Q(".75")*(1-t)<=-Q(".062"))
    check(2*a+Q(".5")-t<=-Q(".064"))
    check(3*a-t/2<=-Q(".064"))
    check(10<600*d/2 and d/2<Q(".22"))
check(12*600/Q(".58")*(8*eh(Q("9.002")-Q(".062")*600)+200000*eh(Q(".003")-Q(".064")*600))<Q(".0004")**2)
check(Q(".0004")/Q(".65")<Q(".0007"))
print("Prime grid, bulk, tail and row scalar inequalities pass.")

base=Path(__file__).resolve().parents[2]/"result"
parts=[
    (base/"lower"/"log-range.log",128,14,35,16,24,-1),
    (base/"certificate/logs/local-035-180.log",128,35,180,32,48,0),
    (base/"certificate/logs/local-180-200.log",128,180,200,16,48,0),
    (base/"certificate/logs/bulk-200-300.log",64,200,300,16,48,1),
    (base/"certificate/logs/bulk-300-450.log",64,300,450,24,96,1),
    (base/"certificate/logs/bulk-450-600.log",64,450,600,24,160,1),
]
cursor=Q(14)
allrows=[]
for name,B,start,stop,step,coarse,mode in parts:
    check(cursor==start)
    rows=[]
    for line in name.read_text().splitlines():
        cells=line.split("#")[0].split()
        if not cells:continue
        l,h,z=map(int,cells[:3])
        check(l==B*cursor and h==l+step and Q(step,B)<=Q(3,8))
        if mode==-1:
            check(z==2*B)
            a,b,c,d,eta,gain=map(hx,cells[3:])
            cost=a+b+c+d
        else:
            check(z==max(15*B//4,3*h//100))
            f,g,s,bulk,used=map(int,cells[3:8])
            check((f,g,s,bulk)==(2,coarse,2*B//3,mode))
            check(0<=used and (bulk or not used))
            a,b,c,d,eta,gain=map(hx,cells[8:])
            cost=c+d
        check(min(a,b,c,d,eta)>=0 and eta<1)
        check(Q(".005")<gain<=Q(h,B)-cost)
        rows.append((gain,cursor,Q(h,B)))
        cursor=Q(h,B)
    check(cursor==stop)
    print(name.name,len(rows),"minimum, left, right",*[str(r) for r in min(rows)])
    allrows.extend(rows)
check(len(allrows)==2108 and cursor==600)
check(min(allrows)[0]==Q(184753971525,35184372088832))

# Independent rational enclosure of Euler's constant via harmonic numbers.
# For m=1024, gamma = H_m-log m-1/(2m)+error,  0<error<1/(12m^2).
# This follows by telescoping the inequalities on the difference of
# H_m-log m-1/(2m), or by the trapezoidal rule for 1/t.
m=1024
gamma_hi=sum(Q(1,i) for i in range(1,m+1))-10*log_bounds(2)[0]-Q(1,2*m)+Q(1,12*m*m)
check(gamma_hi<Q(".577215665"))
delta=Q("4e-7")
available=el(-Q(".577215665"))/(Q(".03")+delta)
check(available>Q("18.71506"))
caps=[Q(s) for s in ("13.617417","4.127022",".753184",".087099")]
total=sum(caps)+2*lh((1+delta)/(Q(".94")-delta))
check(total<Q("18.70848") and available-total-Q(".000020")-Q("1e-8")>Q(".0065"))
for which in ["ray0","ray1"]:
    lines=(base/"ray"/(which+".log")).read_text().splitlines()
    check(lines[-1]=="PASS")
    for line,cap in zip(lines[1:5],caps):
        cost,eta=map(hx,findall(r"0x[0-9a-f.]+p[-+]\d+",line))
        check(0<cost<cap and 0<=eta<Q(".535"))
    mass,charge,diff,peak=map(hx,findall(r"0x[0-9a-f.]+p[-+]\d+",lines[-2]))
    check(mass>Q("18.71506") and charge<Q("18.70848"))
    check(Q(".006521")<diff<=mass-charge)
    print(which,"pre-correction difference",diff)
print("All 2,108 recorded panels and aggregate ray margins pass.")
