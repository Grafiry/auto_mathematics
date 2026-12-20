"""Integer-only independent check of all finite row bounds.

For squarefree e and g|e, writing d=e/g gives
phi(g)/g^3 prod_{p|d}(1-1/p^3)=phi(g)*J3(d)/e^3.
"""
from math import gcd
from fractions import Fraction as Q

def require(condition):
 if not condition:
  raise ArithmeticError("row certificate rejected")

# Elementary rational constants for the analytic row bound.
require(sum(Q(1,k**3) for k in range(1,101))+Q(1,20000)<Q(1203,1000))
require(Q(355,113)**2/6<Q(1646,1000))
require(Q(3141,1000)**2>Q(986,100) and Q(355,113)**4<Q(975,10))
def exp_lower(y):
 term=Q(1)
 res=term
 for k in range(1,81):
  term=term*y/k
  res+=term
 return res
for l,target in ((8,Q(64,100)),(10,Q(546,1000))):
 require(Q(128,100)*(Q(1203,3000)+12*Q(1646,1000)/exp_lower(Q(2*l,3)))<target)
for a in range(1000):
 x,y=Q(a,1000),Q(a+1,1000)
 require((1+y)**2/(8*(2+x))*(1-Q(986,100)*x*x/6+Q(975,10)*y**4/120)<Q(8,100))
# Build Euler and Jordan totients prime-by-prime.
n=3000
ph=list(range(n+1))
j3=[k**3 for k in range(n+1)]
sf=[True]*(n+1)
sf[0]=False
for p in range(2,n+1):
 if ph[p]==p:
  for k in range(p,n+1,p):
   ph[k]-=ph[k]//p
   j3[k]-=j3[k]//(p**3)
  for k in range(p*p,n+1,p*p):
   sf[k]=False
mx=[(0,1,0,0),(0,1,0,0)]
for e in range(1,n+1):
 if not sf[e]:
  continue
 s=0
 for m in range(1,n+1):
  if sf[m]:
   g=gcd(e,m)
   s+=m*m*ph[g]*j3[e//g]
  if m>=e:
   index=int(m>=20)
   a,b=128*1203*s,100*1000*ph[e]*e*e*m**3
   if a*mx[index][1]>b*mx[index][0]:
    mx[index]=(a,b,e,m)
for lim,(a,b,e,m) in zip((Q(155,100),Q(64,100)),mx):
 value=Q(a,b)
 require(value<lim)
 print(f'row maximum at denominator {e} cutoff {m} equals {value} < {lim}')
print('PASS')
