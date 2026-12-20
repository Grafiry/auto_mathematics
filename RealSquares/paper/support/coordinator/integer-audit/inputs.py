"""Exact integer construction of the exponential tables and primorial cutoffs."""
from fractions import Fraction as R
from pathlib import Path
from math import factorial, prod
from bisect import bisect_left,bisect_right
ROOT=Path(__file__).resolve().parent
S=1<<48
A=1<<192
def ceil(x,y):
    return (x+y-1)//y
def need(x):
    if not x:raise ArithmeticError('input certificate')
def boundexp(t):
    # 0<= t <=1, next-term ratio after the last term <=1/72
    need(0<=t<=1)
    q=sum(t**j/factorial(j) for j in range(71))
    z=q+2*t**71/factorial(71)
    return (int(A*q),ceil(A*z.numerator,z.denominator))
def basic():
    # log 2 and Euler's constant from the harmonic numbers.
    lo=sum(R(2,(2*k+1)*3**(2*k+1)) for k in range(70))
    hi=lo+R(3,3**141)
    need(hi<R(69314718056,10**11))
    m=1<<20
    h=sum(A//j for j in range(1,m+1))
    gl=R(h,A)-20*hi-R(1,2*m)
    gh=R(h+m,A)-20*lo-R(1,2*m+2)
    need(R(A,boundexp(gh)[1])>R(56145948356,10**11))
    need(R(A,boundexp(gl)[0])<R(56145948358,10**11))
    print('Exact lower and upper exponential Euler constants passed.')
def grid(b):
    a,c=boundexp(R(1,2*b))
    # lower and upper e^(i/(2b)) in units A, i up to 4*(301+1)*b.
    l=[A];h=[A]
    for i in range(1205*b):
        l.append(l[-1]*a//A)
        h.append(ceil(h[-1]*c,A))
    end=[x//A for x in l[:36*b+1:2]]
    need(end==[x//A for x in h[:36*b+1:2]])
    need(end[-1]==65659969)
    ev=[(S*A//h[i],ceil(S*A,l[i])) for i in range(80*b+1)]
    need(ev[-1][1]==1)
    P=[x for x in range(2,1500) if all(x%j for j in range(2,x))]
    from math import isqrt
    need(all(all(x%j for j in range(2,isqrt(x)+1)) for x in P))
    # The first index with e^(i/(2b)) >= 100000 gives an upper log rounded to the mesh.
    e5=bisect_left(l,100000*A)
    # For each log R=r/b, compute a ceiling for log(8 K(2 log R)).
    j=k=0
    pnum=1
    numer,denom=8,1
    rb=[]
    for r in range(301*b+1):
        while pnum*P[j]*A<=h[4*r]:
            pnum*=P[j]
            numer*=3*P[j]
            denom*=P[j]-1
            j+=1
        while l[k]*denom<A*numer:k+=1
        rb.append(k)
    print(f'Mesh {b}, {len(end)} prime cutoffs, {len(ev)} exponent bounds, {len(rb)} primorial ceilings.')
    with (ROOT/('table%d.txt'%b)).open('w') as f:
        print(b,e5,file=f);print(*end,file=f)
        for u,v in ev:print(u,v,file=f)
        print(*rb,file=f)
if __name__=='__main__':
    basic()
    for b in (64,128):grid(b)
