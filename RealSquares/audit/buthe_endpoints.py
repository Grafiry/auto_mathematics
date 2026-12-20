"""A strict counterexample to the extension of (1.6) to all real arguments.
This diagnosis uses no floating point and is not used in any Lean proof.
"""
from fractions import Fraction as Q
from math import isqrt

def log_bounds(n, m=16):
    # n is a rational in [1,2].  Bound 2 sum_{j>=0} r^(2j+1)/(2j+1).
    if not 1 <= n <= 2:
        raise ValueError('outside reduced interval')
    r = Q(n-1, n+1)
    s = sum(2*r**(2*j+1)/(2*j+1) for j in range(m))
    return s, s+2*r**(2*m+1)/((2*m+1)*(1-r*r))

def theta_bounds(n, den=10**16):
    L, U = log_bounds(2)
    lo=hi=0
    count=0
    for p in range(2,n+1):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        k=p.bit_length()-1
        u,v=log_bounds(Q(p,2**k))
        lo+=(den*(k*L+u))//1
        hi+=(den*(k*U+v))//1 + 1
        count += 1
    return count,Q(lo,den),Q(hi,den)

if __name__=='__main__':
    x=Q(14269,10)
    n,l,u=theta_bounds(x//1)
    print('x',x,'primes',n,'theta in',l,u)
    if not (u<x and (x-u)**2>Q(195,100)**2*x):
        raise ValueError('failure to establish counterexample')
    if not (l<1426 and (1426-l)**2<Q(195,100)**2*1426):
        raise ValueError('failure at preceding integer')
    print('PASS   (1.6) fails at 1426.9 and holds at 1426')
