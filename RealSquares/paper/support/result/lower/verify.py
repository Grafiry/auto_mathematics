"""Independent exact witness search and audit of the 168 lower slabs."""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

def require(b, msg):
 if not b:
  raise ArithmeticError(msg)
x=F(693,1000)
require(sum(x**j/factorial(j) for j in range(11))+2*x**11/factorial(11)<2-F(1,2**14),'radius constant')
require(sum(F(1,factorial(j)) for j in range(6))+F(7,4320)<F(68,25),'upper bound for e')
M=1_300_000
require(F(68,25)**14<M,'cutoff')
lines=(Path(__file__).resolve().parent/'log-range.log').read_text().splitlines()
require(len(lines)==169 and lines[-1].endswith(', PASS'),'complete lower run')
minimum=F(1)
for k,line in enumerate(lines[:-1]):
 items=line.split('#')[0].split()
 l,h,z=map(int,items[:3])
 require((l,h,z)==(14*128+16*k,14*128+16*(k+1),256),'row schedule')
 a,b,c,d,eta,gain=(F(float.fromhex(s)) for s in items[3:])
 require(min(a,b,c,d,eta)>=0 and eta<1,'positive entries')
 require(F('0.13409754')<gain<=F(h,128)-a-b-c-d,'verified lower interval')
 if k==0: first=gain
 minimum=min(minimum,gain)
require(minimum==F(float.fromhex(lines[-1].split()[-2].rstrip(','))),'minimum')
require(first==minimum==F(9436275956273,70368744177664),'published first interval')
print(f'{len(lines)-1} slabs cover 14 <= log(n+1) <= 35, lower margin {minimum}')

# Generate a fresh prime bitmap. Each candidate search is a bounded slice
# between exact quotient endpoints. No C++ nearest-prime arrays are used.
limit=2*M+5
s=bytearray(b'\1')*(limit+1)
s[0]=s[1]=0
for p in range(2,isqrt(limit)+1):
 if s[p]:
  s[p*p:limit+1:p]=bytes((limit-p*p)//p+1)
singles=0
for n in range(1,M+1):
 a=n*n
 b=a+2*n
 if a<limit and s.find(b'\1',a+1,b+1)>=0:
  singles+=1
  continue
 left=max(2,(n+1)//2)
 p=n+1
 while True:
  p=s.rfind(b'\1',left,p)
  require(p>=2,f'no witness at n={n}')
  q=s.find(b'\1',a//p+1,b//p+1)
  if q>=2:
   require(a<p*q<=b and s[p] and s[q],'bad factorization')
   break
print(f'Fresh exact search through {M}, {singles} prime witnesses, {M-singles} products')
print('PASS')
