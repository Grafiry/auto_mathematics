"""Generate candidate integer witnesses. Only the checked Lean instances certify a result."""
import csv, math, pathlib, sys
from functools import lru_cache
S=10**10
def up(n,d): return (n+d-1)//d if d else 0
def ml(x,y):return x*y//S
def mu(x,y):return up(x*y,S)
def dl(x,y):return x*S//y if y else 0
def du(x,y):return up(x*S,y)
def su(x):return math.isqrt(x*S)+1
def sl(x):return math.isqrt(x*S)
def sub(x,y):return max(0,x-y)
def correction(box,m):
 a,b,c,d,x,y,z=box
 ap=(4*S+2*mu(mu(x,x),x))//3+1+2*mu(S-x,c)-2*x
 xn=mu(x,x)
 x3=2*ml(ml(x,x),x)
 iz=mu(S+c,z)
 tot=0
 l=x
 if not (0<m and 0<x<=y<=S):raise ValueError(('range',box))
 for i in range(1,m+1):
  r=x+(y-x)*i//m
  v=sub(S,mu(r,r)+d)
  am=sub((4*ml(v,sl(v))+x3)//3,2*mu(v,x)) if xn<=v else 0
  u=S+c-ml(l,l)
  eta=du(sub(ap,dl(am,u)),l)+iz
  den=ml(sub(S,eta),l)
  if not (0<u and 0<den): raise ValueError(('den',box,i,eta))
  w=mu(10000061000,r)
  drift=sub(min(b,w),dl(ml(sub(a,w),S-u),u)) if u<=S else sub(b,dl(sub(b,w),u))
  f=du(2*mu(u,mu(drift,drift)),den)
  tot+=mu(r-l,f)
  l=r
 return tot
def rows():
 with open(pathlib.Path(__file__).with_name('high-scenes.csv')) as fp:
  reader=csv.reader(fp);next(reader)
  return [tuple(map(int,r)) for r in reader]
def evaluate(scene,n,m,q,adjust=0,lastOff=0,save=False):
 gn,lo,hi,amin,amax,Z,limit=scene
 h0,h1,a0,a1=[a*10000 for a in (lo,hi,amin,amax)]
 D=5 if hi>=5450 else (6 if hi>=2300 else 7)
 bias=lambda t:(t+100*D)*hi*100
 A=bias(1852)
 def rise(b):return min(sub(b,S//2+A)//2,sub(b,2*A)//6)
 def fall(b):
  y=sub(S,b)
  return max(sub(3*y,4*bias(1778))//5,sub(5*y,7*bias(1584))//9,sub(11*y,15*bias(1672))//19)
 gl=lambda b,c:min(rise(b),fall(c+1))
 gh=lambda b,c:min(rise(c),fall(b+1))
 first=max(100*h1,S//2+A+(260+adjust)*100*hi)
 last=S-(3700+lastOff)*100*hi
 if first>last or hi<1000 or last+1+38*h1>S+gl(first,last): first,last=2*S,0
 assert last<first or (1000<=hi and 100*h1<=first and last+1+36*h1<=S and 0<gl(first,last) and 38*h1+last+1<=S+gl(first,last))
 point=lambda i:3499950000+6500150000*i//(n*q)
 def pl(l):
  e=2 if l>=180450*hi else 12 if l>=150450*hi else 51 if l>=120450*hi else 230 if l>=90450*hi else 450
  return max(3500000000,l-e*hi)
 ph=lambda r:min(S,r+2*hi)
 bl=lambda l:max(first,pl(l)-6800*hi)
 bh=lambda r:min(last+1,ph(r))
 def local(l,r):return pl(l)<first+6800*hi or last+1<=ph(r)
 def bulk(l,r):return first<=last and bl(l)<=bh(r)
 def direct(l,r):return S-ph(r),S-pl(l),6920*lo,6920*hi
 def common(l,r):
  b,c=bl(l),bh(r)
  return S-c,S-b,gl(b,c),gh(b,c)
 def cv(B):
  t=1000*(B[0]+B[2])
  for k,v in [(32000,1185),(20000,1150),(10000,1140),(7000,1090),(6000,980),(4000,800),(3000,650),(2200,600),(1388,520)]:
   if k*h1<=t:return v*10000000
  return 1400000000
 def base(b,c):return du(2*b[1],b[1]+b[2]+2*ml(c,h0))
 e=du(2*S,sl(Z*S))+2000000
 counts=0
 def premium(B,isbulk):
  nonlocal counts
  yl,yh,lo,hi=B
  if yh+hi+2*mu(e,h1)<2*a0 or yh+hi<7*h0:return 0
  cl,ch,cu=(9630000000,9630000000,12500000000) if isbulk else (max(10900000000,cv(B)),11850000000,12600000000)
  s0=(yl+lo)//2+ml(cl,h0);s1=(yh+hi+1)//2+mu(ch,h1)
  if min(s0,s1)==0: raise ValueError(('sigma',B,s0,s1))
  z=sub(ml(sub(cl,e),h0),up(a1,Z-1))
  x=min(S,sl(dl(a0,s1)))
  box=(sl(dl(2*yl,yl+hi+2*mu(ch,h1))),su(base(B,cl)),du(mu(cu-cl+e+2000000,h1)+up(2*a1+2*h1,Z-1),s0),du(mu(ch+4000000,h1),s0),x,max(x,min(S,su(sub(S,dl(z,s1))))),up(S,Z))
  counts+=1
  return correction(box,m)
 tot=0
 for i in range(n):
  l=point(i*q);r=point((i+1)*q)
  dlc=premium(direct(l,r),False) if local(l,r) else None
  cbc=premium(common(l,r),True) if bulk(l,r) else None
  for j in range(i*q,(i+1)*q):
   x=point(j);y=point(j+1)
   v=0
   if local(x,y):
    d=direct(x,y);v=base(d,cv(d))+dlc
   if bulk(x,y):v=max(v,base(common(x,y),9630000000)+cbc)
   tot+=mu(y-x,du(v,x))
 return tot,limit*10000-tot,(first,last,n,q,m),counts*m
if __name__=='__main__':
 n,m,q=(list(map(int,sys.argv[1:4])) if len(sys.argv)>=4 else (120,270,40))
 for i,r in enumerate(rows()):
  if len(sys.argv)>4 and r[0] not in map(int,sys.argv[4:]):continue
  try:t,margin,mesh,size=evaluate(r,n,m,q)
  except ValueError as err:print(i,r[0],'invalid',str(err),flush=True);continue
  print(i,r[0],r[-1]*1.e-6,round(t/S,7),round(margin/S,7),size,flush=True)
