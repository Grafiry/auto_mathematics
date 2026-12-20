"""Closed-polytope verification of the power margins in the square-root interval argument.
The proof itself uses algebraic inequalities. This redundant test uses only integers
and rational Gaussian elimination, including eta=0 in the closure.
"""
from itertools import combinations
from fractions import Fraction as F
if not __debug__:raise RuntimeError('run with assertions enabled')
def equalities(E):
    m=[list(map(F,s)) for s in E]
    for j in range(len(E)):
        r=next((r for r in range(j,len(E)) if m[r][j]),None)
        if r is None:return None
        m[j],m[r]=m[r],m[j];a=m[j][j]
        m[j]=[v/a for v in m[j]]
        for r in range(len(E)):
            if r==j:continue
            m[r]=[x-m[r][j]*y for x,y in zip(m[r],m[j])]
    return tuple(-v[-1] for v in m)
def cases(branch):
    # coordinates eta, b, Delta, g, sigma and additive constant
    A=[(1,0,0,0,0,0),(-100,0,0,0,0,1),(0,1,0,0,0,0),(-18,-3,0,0,0,1),
       (-1,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(7,8,-4,-4,-2,-2),
       (0,0,branch,-branch,0,0)]
    vertices=set()
    for s in combinations(A,5):
        x=equalities(s)
        if x is not None and all(sum(a*b for a,b in zip(v,(*x,F(1))))>=0 for v in A):
            vertices.add(x)
    assert vertices
    return sorted(vertices)
def test(x,branch):
    eta,b,D,g,s=x
    t=1-eta
    m=t-D;h=m+b-t;c=2*b-g
    k=h+b-g-s
    f=2+k-m-c
    l=f-m
    e0=2*b+(2-3*t)/2
    z=D-g if branch>0 else F(0)
    w=g-D if branch<0 else F(0)
    q=2*e0+eta
    assert e0>=3*eta/4
    assert k-b+g>=3*t-2-3*b-eta/2>=F(29,2)*eta
    assert k-q>=6*t-4-6*b-3*eta/2>=F(57,2)*eta
    assert 0<=k and k>=b-g and h>=0 and m>=0
    assert f>=F(1,3) and f-k>=F(1,3)
    E=c+l+k+w-f/2-2*b
    assert E==e0-g-min(D,g)-3*s/2
    a=f+q-k-c-l
    r=2*k-f-q
    assert a==2-2*t+2*g+s+eta and a>=0
    assert r==4*t-4-2*D-2*g-s-eta and r<=0
    assert 2*E-q<=-eta
    shift=2*E+(-z-k)/2+a/2
    assert shift==3*b+3-4*t-g/2-3*min(g,D)/2-2*s+eta/2
    assert shift<=-13*eta
if __name__=='__main__':
    for b in (-1,1):
        rows=cases(b)
        for v in rows:test(v,b)
        print('sign',b,'distinct vertices',len(rows))
    print('PASS')
