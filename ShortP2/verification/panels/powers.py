"""Exact affine checks on the hard dyadic range.
Use the relaxation b<=B, Delta>=d0, g,sigma>=0, Delta+g+sigma/2<=E0+xi.
At fixed t the b-range is clipped below by E0+xi>=d0.
"""
from fractions import Fraction as R
def audit(name,ts,Bfun,d0,xi,zet,uniform):
    # For each expression use the relaxed bound E<=E0-g-1.5*sigma.
    # The sharp expression uses max(Delta-g,0); include
    # the dividing plane g=Delta when evaluating piecewise-affine bounds.
    values={}
    def add(**items):
        for k,v in items.items():
            values[k]=min(values.get(k,1),v)
    for t in ts:
        b0=(d0-xi)/2+(3*t-1)/4
        b1=Bfun(t)
        # g=Delta section appears first at E0+xi=2*d0
        for b in [b0,b0+d0/2,b1]:
            assert b<=b1
            E=2*b+(1-3*t)/2
            h=E+xi
            pts=[(d0,0,0),(h,0,0),(d0,h-d0,0),(d0,0,2*(h-d0))]
            if h>=2*d0:
                pts.extend([(d0,d0,0),(h/2,h/2,0),(d0,d0,2*(h-2*d0))])
            for Delta,g,sig in pts:
                Delta,g,sig=map(R,(Delta,g,sig))
                k=2*b-Delta-g-sig
                q=2*E+zet
                a=t-Delta
                l=1-2*t+Delta-sig
                c=2*b-g
                f=1-t-sig
                z=max(0,Delta-g)
                e=c+l+k+max(0,g-Delta)-f/2-2*b
                assert e==E-g-min(g,Delta)-3*sig/2
                assert f-l==a
                add(kappa=k,L=l,F_K3=f-3*k,F_KCL=f-k-c-l,
                    K_over_r=k-b+g,shift_fit=k/2-q,
                    stationary_err=f-(E-Delta-g-sig/2))
                if uniform:
                    add(diag=Delta,hard_first=q/2-e,
                        hard_second=(3*z+3*k+c-a-R(7,5)*q)/8-e)
    assert values['kappa']>R('.121') and values['L']>R('.068')
    assert values['F_K3']>R('.02') and values['F_KCL']>R('.07')
    assert min(values.values())>0
    if uniform:
        assert values['diag']>=R('1e-6')
        assert values['hard_first']>=R('5e-6')
        assert values['hard_second']>=R('0.0000876')/8
    print(name, 'minima in 1e-12 units, rounded down', {k:v*10**12//1 for k,v in values.items()})
if not __debug__: raise RuntimeError('assertions required')
nu=R('0.000001')
audit('general',[R('.434'),R('.436')],lambda t:R('.09'),R(0),R('.0001'),R('.001'),False)
audit('uniform',[R('.43401')-nu,R('.43535')-nu],lambda t:(76*(t+nu)-27-R('.00072'))/68+2*nu,nu,nu/10,10*nu,True)
for (name,t,d) in [('A',R('.4348'),R('.52368')),('B',R('.4345'),R('.52304'))]:
    audit(name,[t-nu],lambda h:d-h+nu,nu,nu/10,10*nu,True)
