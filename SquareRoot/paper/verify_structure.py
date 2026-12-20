"""Independent algebraic and finite checks for the upper sieve.

The affine checks and the two counting tests are independent of
the exponent enumeration. They neither
import nor read verify_level.py. Finite tests are regression tests.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def exponents(eta, b, delta, g, sigma):
    """Work from the multiplicative definitions. Both choices of j are affine."""
    t = 1 - eta
    m = t - delta
    h = m + b - t
    c = 2*b - g
    k = h + b - g - sigma
    f = 2 + k - m - c
    ell = f - m
    e0 = 2*b + 1 - F(3, 2)*t
    rough = c + 2*h + f/2 - m - 2*b
    q = 2*e0 + eta
    u = F(1, 3) - 6*eta - b
    v = rough + eta/4
    assert h - b == -delta
    assert m == F(2, 3) + 5*eta + u + h
    assert f == 2 - t - sigma
    assert rough == e0 - delta - g - sigma/2
    assert F(1, 6) - e0 == 2*u + F(21, 2)*eta
    assert f - k == F(1, 3) + 14*eta + 2*u + (delta-eta) + g
    assert e0 == v + (delta-eta) + g + sigma/2 + 3*eta/4
    assert k - (b-g) == F(29, 2)*eta + 3*u + 2*v + delta + 2*g
    assert k - q == F(57, 2)*eta + 6*u + 2*v + delta + g
    a1 = f + q - k - c - ell
    a2 = 2*k - f - q
    assert a1 == 3*eta + 2*g + sigma
    assert a2 == -5*eta - 2*delta - 2*g - sigma
    assert a1 + a2 == k - c - ell
    for j in (delta, g):
        rho, weight = j - delta, g - j
        e = c + ell + k + weight - f/2 - 2*b
        assert e == e0 - g - j - F(3, 2)*sigma
        assert 2*e - q == -eta - 2*g - 2*j - 3*sigma
        assert (2*e + (rho-k+a1)/2
                == -F(27, 2)*eta - 3*u - g/2 - F(3, 2)*j - 2*sigma)


def unfiltered_example():
    """Check the concluding remark, including the active region for small eta."""
    for eta in (F(0), F(1, 324)):
        b = F(1, 3) - 6*eta
        delta = F(1, 12)
        f = 1 + eta
        ell = f - (1 - eta - delta)
        c = 2*b
        k = c - delta
        e0 = 2*b + 1 - F(3, 2)*(1-eta)
        v = e0 + eta/4 - delta
        q = 2*e0 + eta
        assert b >= delta and ell > 0 and v >= 0
        e = c + ell + k - f/2 - 2*b
        unfiltered = 2*e + (f+q-k-c-ell-k)/2
        assert unfiltered == F(1, 24) - F(27, 2)*eta
        assert unfiltered - delta/2 == -F(27, 2)*eta


def residue(a, r):
    return min(a % r, (-a) % r)


def shift_tests():
    """Compare coefficient identities, retaining translated interval endpoints."""
    trials = 0
    saw = set()
    for r in range(1, 15):
        for s in range(1, 2*r):
            if gcd(r, s) != 1:
                continue
            inv = pow(s, -1, r) if r > 1 else 0
            R = max(r, s)//2 + 1  # r,s < 2R
            if R >= 2*min(r, s):
                continue
            for H in sorted({F(1), F(3, 2), F(R), F(r+2), F(R+2, 2)}):
                rho = min(F(1), H/R)
                assert rho*R >= 1
                hs = range(1, int(H)+1)
                actual = Counter(i*s-j*r for i in hs for j in hs)
                assert all(residue(inv*k, r) <= 2*rho*r for k in actual)
                K = max(11, 2*R)
                # These are the two orthogonality conditions in the Fourier formula.
                for k in range(-K, 4*K+1):
                    rhs = sum((i-inv*k) % r == 0 and r <= i*s-k <= r*H for i in hs)
                    assert rhs == actual[k]
                for Q in (1, 4, 9):
                    J = [v for v in range(Q+1) if residue(inv*v, r) <= rho*r]
                    assert 4*len(J) >= (Q+1)*rho
                    diffs = Counter(i-j for i in J for j in J)
                    assert max(diffs.values()) == len(J)
                    assert all(residue(inv*q, r) <= 2*rho*r for q in diffs)
                    upper = (4 if Q == 4 else 2)*K
                    I = range(K, upper)
                    common = range(K-Q, upper)
                    allowed = [k for k in common if residue(inv*k, r) <= 3*rho*r]
                    assert len(allowed) <= 60*K*rho
                    translated = Counter()
                    for k in allowed:
                        for j in J:
                            if k+j in I and actual[k+j]:
                                translated[k+j] += actual[k+j]
                    assert translated == Counter({k: len(J)*actual[k] for k in I if actual[k]})
                    # Extend the square to all k and compare each ordered coefficient
                    # with the formula on I intersect (I-q).
                    expanded = Counter((k+i, k+j) for k in common for i in J for j in J
                                       if k+i in I and k+j in I)
                    grouped = Counter({(k+q, k): count for q, count in diffs.items()
                                       for k in I if k+q in I})
                    assert expanded == grouped
                    if translated:
                        saw.add("nonempty")
                    if any(x > len(J) for x in translated.values()):
                        saw.add("multiplicities")
                    if len(J) == 1:
                        saw.add("singleton")
                    if rho < F(1, 3):
                        saw.add("sparse")
                    if r == 1:
                        saw.add("unit")
                    trials += 1
    assert {"sparse", "unit", "singleton", "multiplicities", "nonempty"} <= saw
    return trials


def ratio_tests():
    """Compare exact multiplicities to the majorant with unrestricted partner."""
    trials = 0
    for D, R, L in product((1, 3, 7), (1, 5, 13), (1, 3, 8)):
        triples = [(d, r, s, d*r*s)
                   for d in range(D, 2*D) for r in range(R, 2*R)
                   for s in range(R, 2*R) if gcd(r, s) == 1]
        products = Counter(c for _, _, _, c in triples)
        for H, q in product((1, 2, 6), (1, 5, 12, 15)):
            eligible = Counter(c for d, r, s, c in triples
                               if residue((pow(s, -1, r) if r > 1 else 0)*q, r)*R
                               <= 2*min(R, H)*r)
            weights = Counter()
            for c, freq in eligible.items():
                for ell in range(L, 2*L):
                    weights[F(ell, c)] += freq
            # No extra 1 in the count of positive multiples up to 2L-1.
            bound = sum(first*second*(((2*L-1)*gcd(c, e))//c)
                        for c, first in eligible.items() for e, second in products.items())
            assert sum(w*w for w in weights.values()) <= bound
            values = sorted(weights)
            assert all((b-a)*(8*D*R**2)**2 >= 1 for a, b in zip(values, values[1:]))
            trials += 1
    return trials


def divisor_tests():
    """Extract the zero coefficient of the product in (6) exactly."""
    divisors = {n: [d for d in range(1, n+1) if n % d == 0] for n in range(1, 65)}
    mu = {1: 1}
    for n in range(2, 65):
        mu[n] = -sum(mu[d] for d in divisors[n] if d < n)
    for m, n in product(divisors, repeat=2):
        zero = sum(mu[d] for d in divisors[m] for b in divisors[n] if d == b)
        assert zero == int(gcd(m, n) == 1)
    return len(divisors)**2


if __name__ == "__main__":
    # An affine function in five variables is fixed by these six evaluations.
    for index in range(-1, 5):
        exponents(*(F(i == index) for i in range(5)))
    print("Affine identities and nonnegative margins verified on both branches")
    unfiltered_example()
    print("Residue restriction example verified on [0, 1/324]")
    print("Coprimality pairs", divisor_tests())
    print("Restricted shift blocks", shift_tests())
    print("Ratio multiplicity and spacing tests", ratio_tests())
    print("PASS")
