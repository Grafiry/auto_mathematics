#!/usr/bin/env python3
"""Independent integer-domain diagnostic on the finite portion of Büthe Thm. 2.
Not an input of the Lean proof. Only the Python standard library is used.
"""
from math import isqrt
N=10_000_000
B=60
S=1<<B
M=15
# log t = 2 * atanh((t-1)/(t+1)). Here 1 <= t <= 2, so r <= 1/3.
# Tail <= 2*3^(-2M-1)/((2M+1)*(1-1/9)).
TAIL=(18*S + 8*(2*M+1)*3**(2*M+1)-1)//(8*(2*M+1)*3**(2*M+1))

def reduced(a,b):
    """Bounds, times S, for 2*atanh(a/b), where 0 <= 3*a <= b."""
    if not 0 <= 3*a <= b or not b>0: raise ValueError('bad ratio')
    l=(a*S)//b
    h=(a*S+b-1)//b
    ll=(l*l)>>B
    hh=(h*h+S-1)>>B
    low=high=0
    for i in range(2*M-1,0,-2):
        low=(low*ll>>B)+S//i
        high=((high*hh+S-1)>>B)+(S+i-1)//i
    return (2*l*low)>>B,((2*h*high+S-1)>>B)+TAIL

L2,H2=reduced(1,3)
def log_prime(p):
    k=p.bit_length()-1
    a=p-(1<<k)
    b=p+(1<<k)
    l,h=reduced(a,b)
    return k*L2+l,k*H2+h

def check():
    sieve=bytearray(b'\1')*(N+1)
    sieve[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if sieve[p]:sieve[p*p:N+1:p]=bytes((N-p*p)//p+1)
    # On any integer plateau, sqrt(t)-theta(t)/sqrt(t) increases.
    # Test the lower inequality at 1 and every prime and the upper inequality
    # at each p-1 >= 1423 and at N.
    lo=hi=0
    least=(1,1,1)
    largest=(0,1,0)
    cnt=0
    for p,b in enumerate(sieve):
        if not b:continue
        n=p-1
        if n>=1423:
            v=n*S-lo
            if v>0 and (20*v)**2>39**2*n*S*S:raise ValueError(('upper',n))
            if v>0 and v*v*largest[1]>largest[0]*n:largest=(v*v,n,n)
        x,y=log_prime(p)
        lo+=x
        hi+=y
        u=p*S-hi
        if u<=0 or (20*u)**2<=p*S*S:raise ValueError(('lower',p))
        if u*u*least[1]<least[0]*p*S*S:least=(u*u,p*S*S,p)
        cnt+=1
    v=N*S-lo
    if v>0 and (20*v)**2>39**2*N*S*S:raise ValueError(('upper',N))
    if v>0 and v*v*largest[1]>largest[0]*N:largest=(v*v,N,N)
    print('PASS integer lower (1.7) on [1,10000000] and integer upper (1.6) on [1423,10000000]')
    print('primes',cnt,'fixed-point bits',B,'theta enclosure width at N',hi-lo,'units')
    print('minimum normalized lower estimate at',least[2],'maximum upper estimate at',largest[2])
    print('decimal outward bounds',isqrt(least[0]*10**18//least[1]),isqrt(largest[0]*10**18//(largest[1]*S*S))+1,'/ 1e9')
if __name__=='__main__':check()
