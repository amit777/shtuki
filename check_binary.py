"""Test the two-variable reduction and its endpoint with exact arithmetic.

All analytic data come from invariant derivatives of the CM curve of
discriminant -7. No Frobenius expansion is used to generate theta.
"""
from fractions import Fraction
from math import comb, factorial, lcm

from integral_jets import CMJets, cm_derivatives, first_box, valuation, vf


def check_binary_unit(p):
    """Check theta(X+Y) exp(-a (X+Y)(X^p+Y^p)/p) coefficient by coefficient."""
    assert pow(-7, (p-1)//2, p) == p-1
    q, d = p*p, p+1
    top = 2*(q-1)
    g, _ = cm_derivatives(top)
    # Invariant derivatives of exp(-g), by theta' = -g' theta.
    theta = [1] + [0]*top
    for n in range(2, top+1, 2):
        theta[n] = -sum(comb(n-1, j-1)*g[j]*theta[n-j] for j in range(2, n+1, 2))
    c = Fraction(g[d], factorial(d))  # -a/p
    assert valuation(c.denominator, p) == 1
    for n in range(0, top+1, 2):  # all odd degrees vanish by parity
        # At total degree n, term k is weights[k] times
        # (X^p + Y^p)^k (X + Y)^(n-pk). Use one denominator per degree.
        weights = [c**k * Fraction(theta[n-d*k], factorial(k)*factorial(n-d*k))
                   for k in range(n//d + 1)]
        den = lcm(*(w.denominator for w in weights))
        modulus = p**valuation(den, p)
        if modulus == 1:
            continue
        row = [0]*(n+1)
        for k, w in enumerate(weights):
            scale = (w.numerator * (den//w.denominator)) % modulus
            if scale == 0:
                continue
            for h in range(k+1):
                shift = h*p
                factor = (scale * comb(k, h)) % modulus
                for i in range(max(0, n-q+1-shift), min(q-shift, n-p*k+1)):
                    row[i+shift] += factor * comb(n-p*k, i)
        for r in range(max(0, n-q+1), min(q, n+1)):
            assert row[r] % modulus == 0, (p, r, n-r)
    print(f"p={p}  all {q*q} binary coefficients integral, constant term 1")


def check_two_cycle():
    """Independent p=5 example using the order-four Fourier frame, labels +1,-1."""
    p = 5
    q = p*p
    assert -p % 4 == 3
    g, h = cm_derivatives(2*(q-1))
    assert h[1] % p
    # Check the integral parameter substitution directly, also for mixed orders.
    for i in range(q):
        for j in range(q):
            assert valuation(h[i+j], p) >= vf(i, p) + vf(j, p)

    # T is the derivative table of the theta product. Orthogonality gives the
    # derivative of log Theta as -16 g[i+j] if i=j mod 4, and zero otherwise.
    T = {(0, 0): 1}
    minima = {}
    for i in range(q):
        for j in range(q):
            if i+j:
                u, v = (i-1, j) if i else (0, j-1)
                T[i, j] = -16*sum(
                    comb(u, a)*comb(v, b)*T[a, b]*g[i+j-a-b]
                    for a in range(u+1) for b in range(v+1)
                    if (i-a-j+b) % 4 == 0)
            f = vf(i, p)+vf(j, p)
            val = valuation(T[i, j], p)-f
            if i:
                val = min(val, minima[i-1, j])
            if j:
                val = min(val, minima[i, j-1])
            minima[i, j] = val
            # Once the integral parameters span the box, monomial multipliers
            # isolate any lower coefficient. Compare only at the end.
            assert f+val == first_box((i, j), p), (i, j, f+val)
    assert vf(24, p)+minima[24, 0] == 4
    print("p=5  all 625 two-cycle jet ideals agree with the formula")


def check_boundary():
    nu = (9, 1, 0, 0)
    curve = CMJets(sum(nu))
    j, _ = curve.minimum(nu, 3)
    assert j == 3 and valuation(curve.jet(nu, (1,)*6), 3) == j
    # Extending the expression would give floor(9/3)-1, which is too low.
    assert j != 9//3-1
    try:
        first_box(nu, 3)
    except ValueError:
        pass
    else:
        raise AssertionError("first_box accepted a boundary order")
    print("p=3  at (9,1,0,0) the exact minimum is 3, naive extension gives 2")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled")
    for prime in (3, 5, 13):
        check_binary_unit(prime)
    check_two_cycle()
    check_boundary()
