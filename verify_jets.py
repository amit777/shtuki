"""Exact checks of the integral jet comparison. Run python3 verify_jets.py."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, ceil

from integral_jets import (CMJets, bound, cm_derivatives, first_box, multiindices,
                           orbit_degree, packing, valuation, vf)


def check_curve(p):
    # Independent univariate arithmetic certificate for the four-variable box.
    top = 4 * (p*p - 1)
    g, h = cm_derivatives(top)
    d = p + 1
    a, b = -Q(p*g[d], factorial(d)), -Q(p*p*g[p*d], factorial(p*d))
    assert a.denominator % p and b.denominator % p
    assert (a.numerator + a.denominator) % p == 0
    assert (b.numerator + b.denominator) % p == 0
    # R = theta * exp(-a z^d / p - b z^(pd) / p²)
    g[d] = g[p*d] = 0
    r = [1] + [0]*top
    for n in range(2, top+1, 2):
        r[n] = -sum(comb(n-1, j-1)*g[j]*r[n-j] for j in range(2, n+1, 2))
    assert h[1] % p
    for y in (h, r):
        for n, entry in enumerate(y):
            assert valuation(entry, p) >= n // p, (p, n)
    print(f"p={p}  a,b both -1 mod p, parameter and residual checks through {top}")


def check_entire_box(curve):
    # Since the integral parameter ring fills the box, a monomial can
    # isolate any lower coefficient. Prefix minima compute the ideal.
    p = 3
    minima = {}
    for nu in product(range(p*p), repeat=4):
        f = sum(vf(a, p) for a in nu)
        best = valuation(curve.theta(nu), p) - f
        for i, a in enumerate(nu):
            if a:
                prev = nu[:i] + (a-1,) + nu[i+1:]
                best = min(best, minima[prev])
        minima[nu] = best
        actual = f + best
        assert actual == first_box(nu, p), (nu, actual)
        assert actual >= bound(nu, p)[0]
    print(f"p={p}  {len(minima)} box indices agree with direct theta coefficients")


def check_generators(curve, p):
    total = exact = loose = worst = 0
    for n in range(15):
        for nu in multiindices(n, 4):
            total += 1
            actual, _ = curve.minimum(nu, p)
            lower, forced = bound(nu, p)
            assert actual >= lower, (p, nu, lower, actual)
            if forced:
                assert actual == lower == valuation(curve.theta(nu), p)
            gap = actual - ceil(lower)
            loose += gap > 0
            worst = max(worst, gap)
            if max(nu) < p*p:
                exact += 1
                assert actual == first_box(nu, p), (p, nu, actual)
    print(f"p={p}  {total} direct generator minima, {exact} inside box agree,"
          f" {loose} strict after rounding the general bound, largest gap {worst}")


def check_seating(p):
    """Compare the same multiplier 1 + b_3^2 with the entire local image."""
    curve = CMJets(2*p + 2)
    adjacent = (p, p, 1, 1)
    alternating = (p, 1, p, 1)
    assert sorted(adjacent) == sorted(alternating)
    values = []
    for nu, expected in ((adjacent, 1), (alternating, 0)):
        assert orbit_degree(nu, p) == 0
        derivative = curve.theta(nu) + curve.jet(nu, (3, 3))
        actual, _ = curve.minimum(nu, p)
        assert actual == valuation(derivative, p) == expected == first_box(nu, p)
        values.append(derivative)
    if p == 3:
        assert values == [-41136291840, 4721728000]
    print(f"p={p}  adjacent and alternating orders give minima 1 and 0"
          " with the same multiplier 1 + b_3^2")


def check_examples(curve):
    assert pow((-9239) % 23, 11, 23) == 22 and -23 % 5 == 2
    assert Q(100, 23) - 3 == Q(31, 23)
    assert first_box((100, 3, 0, 0), 23) == 1
    for p in (3, 13):
        assert pow((-7) % p, (p-1)//2, p) == p-1 and -p % 5 == 2
        assert first_box((p,)*4, p) == 2
        assert first_box((p+1,)*4, p) == 0
        for k in (1, 2, 3):
            for nu in product(range(min(p*p, 10)), repeat=k):
                c = packing(nu, p)[0]
                assert first_box(nu, p) == sum(a//p for a in nu) - c*(p-1)/(p-2)
    nu = (3, 3, 3, 3)
    assert orbit_degree(nu, 3) == 0 and bound(nu, 3) == (Q(3, 2), False)
    assert valuation(curve.theta(nu), 3) == 4
    assert valuation(curve.jet(nu, (2, 3)), 3) == curve.minimum(nu, 3)[0] == 2
    for nu, v in [((27, 0, 0, 1), 9), ((54, 0, 0, 2), 18),
                  ((81, 0, 0, 3), 28), ((169, 13, 0, 0), 1)]:
        p = 13 if nu[0] == 169 else 3
        assert bound(nu, p) == (v, True) and valuation(curve.theta(nu), p) == v
    print("isolated pair, short cycles, four-cycle collision and higher orders agree")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled")
    curve = CMJets(200)
    check_examples(curve)
    for prime in (3, 13):
        check_curve(prime)
        check_seating(prime)
    check_entire_box(curve)
    for prime in (3, 13):
        check_generators(curve, prime)
