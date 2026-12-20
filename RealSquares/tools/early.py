"""Generate bounds for the finite arithmetic tests in EarlyCalc and EarlyOuter.
Numerical claims are checked by the Lean kernel. This script only proposes them."""
from pathlib import Path
import math
import sys
from functools import lru_cache
from dickman import rows as J
from moment import rows as M
from groups import groups
from fractions import Fraction

S=10**10
eps=2000000
def up(n,d):return (n+d-1)//d if d else 0
def mu(x,y):return up(x*y,S)
def ml(x,y):return x*y//S
def dl(x,y):return x*S//y if y else 0
def du(x,y):return up(x*S,y)
def sl(x):return math.isqrt(S*x)
def elo(x):
 y=S+x//262144
 for _ in range(18):y=ml(y,y)
 return y
def em(x):return du(S,elo(min(30*S,max(x,0))))
def evalp(t,r,table):
 i,d=divmod(r*512,t)
 a=table[i]
 z=a[0]*t**5+a[1]*d*t**4+a[2]*d**2*t**3+a[3]*d**3*t**2+a[4]*d**4*t+a[5]*d**5
 return max(0,z)//(t**4*2**58)
def jL(x):
 if x<=S:return max(x,0)
 if x>=16*S:return 17810723000
 return max(0,evalp(S,x,J)-(3*S//50000000+2))
def jH(x):
 if x<=S:return max(x,0)
 if x>=16*S:return 17810725001
 return evalp(S,x,J)+(3*S//50000000+2)
def mL(x):
 if 16*x<=S:return 0
 if x>=8*S:return 26715900000
 return max(0,evalp(S,x,M)-(11*S//1000000+2))
def mH(x):
 if 16*x<=S:return 0
 if x>=8*S:return 26716100001
 return evalp(S,x,M)+(11*S//1000000+2)
def node(a,b,n,i):return a+(b-a)*i//n
def form(k,n,m):
 l,h,_,a,z,c=groups[k]
 low=round(S*l)
 # K = (1/2+.595/Hmax)/lam
 boost=5950000000*S//round(S*h) if h else 0
 scale=dl(S//2+boost,10000120500)
 return low,scale,a*S//1000,up(a*1000*z,z-1)*10000,z,n,m
def calc(v,i,stats=None):
 low,scale,a,amax,pmin,n,fine=v
 gap=up(amax,pmin-1)
 twoRoot=du(2*S,sl(pmin*S))
 bias0=eps+twoRoot
 end=3500000000+du(eps+2*em(ml(3500000000,low)//2),low)
 u=node(a,end,n,i);r=node(a,end,n,i+1)
 span=mu(r,em(ml(max(a,u-gap),low)-bias0))
 l=max(a,u-min(gap,span))
 b=du(eps+min(twoRoot,2*em((ml(l,low)-bias0)//2)),ml(l,low))
 e=du(gap,l)
 zl=dl(scale,r)-S//2;zh=du(scale,l)-S//2
 d=2*e+up(e,pmin-1)
 alpha=sl(dl(S,r)-10000120500)
 x0=sl(dl(a,r))
 g=jL(zl); h=jL(zh);pad=du(d,g)
 top=min(15000000000,du(mH(zh),h)+mu(15000000000,pad))
 if not (0<l and 0<ml(l,low) and S//2<g and 0<h and 0<d and 0<x0<=S): raise ValueError(v,i)
 nf=1 if zl>=43500000000 else fine
 acc=0;worst=0
 for t in range(nf):
    x=node(x0,S,nf,t);y=node(x0,S,nf,t+1)
    U=max(1,min(S,du(jH(zh-ml(x,x)),h)+pad))
    o=max(0,zl-mu(y,y))
    lower=dl(mL(o-d),jH(o)+d)
    ee=up(S,pmin)+du(max(0,top-lower),x)
    if ee>=S:raise ValueError(v,i,t,ee)
    delta=max(0,10000060300-dl(ml(alpha,S-U),y))
    acc+=up((y*y-x*x)*delta**2,S*U*(S-ee))
    worst=max(worst,ee)
 if stats is not None:
    stats[0]+=nf
    stats[1]=max(stats[1],worst)
 den=ml(9999990000,g)
 charge=mu(du(S,l)-S,du(S,den)-5614594700)+du(b+acc,den)
 return mu(up((r-u)*(r+u)*S,2*u*r),charge)
def prelim(k,n,m,verbose=True):
 v=form(k,n,m)
 stats=[0,0]
 bounds=[calc(v,i,stats) for i in range(n)]
 low,scale,a,am,z,_,_=v
 end=3500000000+du(eps+2*em(ml(3500000000,low)//2),low)
 # The following floating values are for work scheduling only.
 cap=(S/end+math.log(3499900000/am)-.5/(z-1))*.56145947
 early=sum(bounds)/S
 # provisional small prime budget
 l0=low/S
 sm=0.00003
 if am>500000000:
    sm=0.0002
    for i in range(320):
       t0=500000000+(am-500000000)*i//320
       t1=500000000+(am-500000000)*(i+1)//320
       zmin=dl(scale,t1)-S//2
       sm+=(du(S,ml(9999990000,jL(zmin)))-5614594700)/S*(S/t0-S/t1)
 rep=(.483 if l0<40 else .372)/(z-1)
 tail=3.41*l0*math.exp(-l0/3)
 limit=cap-sm-rep-tail-.005-groups[k][-1]/10**6
 if verbose:
    print('%02d n%d m%d ops %d, eta %.5f, cap %.7f small %.7f repeat %.7f tail %.7f early %.7f net %.7f'%
        (k,n,m,stats[0],stats[1]/S,cap,sm,rep,tail,early,limit-early),flush=True)
 return v,bounds,limit-early
initial=[(180,110),(160,90),(90,48),(128,80),(100,50),(160,85),(192,100),
 (224,125),(286,160),(310,170),(480,224),(510,250),(510,250),(560,270),
 (510,248),(460,220),(310,146),(250,128),(290,142)]
if __name__=='__main__':
 for i,(n,m) in enumerate(initial):
    if not sys.argv[1:] or i in list(map(int,sys.argv[1:])):prelim(i,n,m)
