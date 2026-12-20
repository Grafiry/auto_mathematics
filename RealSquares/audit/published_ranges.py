#!/usr/bin/env python3
"""Optional remeasurement of two published finite ranges. No theorem imports it."""
from math import gcd, isqrt
from buthe_integers import S, log_prime

def odd_primes(n):
    # The index k denotes 2k+1, starting at 1.
    c=(n+1)//2
    a=bytearray(b'\1')*c
    a[0]=0
    for k in range(1,(isqrt(n)+1)//2):
        p=2*k+1
        if a[k]:
            i=(p*p)//2
            a[i::p]=bytes(1+(c-1-i)//p)
    yield 2
    for k,b in enumerate(a):
        if b:yield 2*k+1

def rosser():
    n=10**8
    # Strict enclosures in Ptwo.eg_inv_bounds, then outward rounding.
    lo=(56145947*S)//10**8
    hi=(56145949*S+10**8-1)//10**8
    mingap=S
    minarg=None
    worst=0
    upperarg=None
    count=0
    for p in odd_primes(n):
        a,b=log_prime(p)
        if p>2:
            if lo<=b:raise ValueError(('left limit',p,lo,b))
            if lo-b<mingap:mingap,minarg=lo-b,p
        lo=lo*p//(p-1)
        hi=(hi*p+p-2)//(p-1)
        d=max(0,hi-a)
        if d*d*p>=4*S*S:raise ValueError(('right value',p,hi,a))
        if p*d*d>worst:worst,upperarg=p*d*d,p
        count+=1
    _,b=log_prime(n)
    if lo<=b:raise ValueError(('end',n,lo,b))
    if lo-b<mingap:mingap,minarg=lo-b,n
    print('PASS Rosser and Schoenfeld, Thm 23 on [2,10^8], primes',count)
    print('minimum lower gap >=',mingap*10**12//S,'/1e12, at',minarg)
    print('scaled upper deviation <=',isqrt(worst*10**12//(S*S))+1,'/1e6, at',upperarg)
    # This establishes both inequalities between consecutive primes as well.
    # log(t) is increasing, and log(t)+2/sqrt(t) is increasing for t>1.

def ramare():
    # Real D from 1 through 100. Over [n,n+1), raw(D)=raw(n).
    lo=hi=0
    c=133258227*S//10**8
    C=(133258228*S+10**8-1)//10**8
    worst=0
    for n in range(1,101):
        if all(n%(p*p)!=0 for p in range(2,isqrt(n)+1)):
            phi=sum(gcd(j,n)==1 for j in range(1,n+1))
            lo+=S//phi
            hi+=(S+phi-1)//phi
        end=min(100,n+1)
        a,_=log_prime(n)
        _,b=log_prime(end)
        # Triangle-free direct two-sided enclosure. The larger square root
        # and both extreme logarithms are used even at excluded right limits.
        v=max(hi-a-c,b+C-lo)
        if 4*v*v*end>=9*S*S:raise ValueError(('R-A',n))
        if v*v*end>worst:worst,worstn=v*v*end,n
    print('PASS Ramare-Akhilesh G_1 on [1,100], bound 1.5')
    print('largest scaled enclosure <=',isqrt(worst*10**12//(S*S))+1,'/1e6, starting at',worstn)

if __name__=='__main__':
    ramare()
    rosser()
