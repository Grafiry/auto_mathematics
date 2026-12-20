"""Find a prime or a product of two primes in each required half interval."""
from math import isqrt
from collections import Counter

def need(value):
    if not value: raise ArithmeticError("prime table check")

B=1_300_000
limit=2*B+5
s=bytearray([1])*(limit+1)
s[0]=s[1]=0
for d in range(2,isqrt(limit)+1):
    if s[d]:
        s[d*d::d]=bytes((limit-d*d)//d+1)
tot=Counter()
longest=(0,0,0)
def witness(n,a,b):
    global longest
    if a<limit:
        q=s.find(b'\1',a+1,b)
        if q>=2:
            need(a<q<b and s[q]==1)
            tot[1]+=1
            return
    tries=0
    p=n+1
    while True:
        p=s.rfind(b'\1',max(2,(n+1)//2),p)
        if p<2: raise ArithmeticError(("missing witness",n,a,b))
        tries+=1
        r=(b-1)//p
        need(r<=limit)
        q=s.find(b'\1',a//p+1,r+1)
        if q>=2:
            need(s[p]==s[q]==1 and a<p*q<b)
            tot[2]+=1
            longest=max(longest,(tries,n,a))
            return
for n in range(1,B+1):
    a=n*n
    if n>1:witness(n,a,a+n)
    witness(n,a+n,a+2*n+1)
need(tot[1]+tot[2]==2*B-1)
print("Checked",2*B-1,"strict half intervals, through n =",B)
print("prime witnesses",tot[1],"two-prime witnesses",tot[2])
print("longest scan (length, n, left endpoint)",longest)
print("PASS")
