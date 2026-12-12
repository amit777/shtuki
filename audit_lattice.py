"""Independent exact stress tests of the truncated theta lattice.

This path starts from the duplication law. It imports no other project module.
All computations use integers or rational numbers, including Q[sqrt(5)].
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial, lcm, prod


def convolution(a, b, n):
    return sum(a[j] * b[n-j] for j in range(n+1))


def duplication(top):
    """Ordinary coefficients, with t^2 = (wp(z+T)-7)/112 at T=(7,0)."""
    t = [Q(0)] * (top+1)
    t[1] = Q(1)
    t2 = [Q(0)] * (top+1)
    theta = [Q(0)] * (top+1)
    theta[0], theta[2] = Q(1), Q(-4)
    sq, fourth = theta.copy(), theta.copy()
    for n in range(2, top+1, 2):
        # t'' = 21 t + 224 t^3. The coefficient of t^3 needed here
        # uses only t^2 in degrees strictly below n.
        if n < top:
            t[n+1] = (21*t[n-1] + 224*convolution(t2, t, n-1))/(n*(n+1))
        t2[n] = convolution(t, t, n)
        sq[n] = convolution(theta, theta, n)
        fourth[n] = convolution(sq, sq, n)
        correction = 112*sum(convolution(t2, t2, j)*fourth[n-j]
                             for j in range(4, n+1, 2))
        # theta(2z) = theta(z)^4 (1 - 112 t(z)^4).
        # At n >= 4 theta[n] has so far been set to zero in fourth[n].
        if n >= 4:
            theta[n] = (fourth[n]-correction)/(2**n-4)
            sq[n] += 2*theta[n]
            fourth[n] += 4*theta[n]
        assert (2**n)*theta[n] == fourth[n]-correction
    assert theta[2:7:2] == [Q(-4), Q(-4, 3), Q(8, 15)]
    return theta, t


def log_coeff(theta, d):
    # Solve theta' = theta * (log theta)' one degree at a time.
    deriv = []
    for k in range(1, d+1):
        deriv.append(k*theta[k]-sum(deriv[i]*theta[k-1-i] for i in range(k-1)))
    return deriv[-1]/d


def p_order(x, p):
    if not x:
        return float("inf")
    n, d = x.numerator, x.denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def check_box(p, dim):
    """Check the corrected one-form unit and parameter in the FULL box.

    A coefficient at alpha for any L is its all-ones value times c^alpha.
    Permuting indices with all coefficients 1 leaves the series unchanged.
    Neither reduction calls the binary argument or the cube identity.
    """
    q, d = p*p, p+1
    top = dim*(q-1)
    theta, t = duplication(top)
    c = -log_coeff(theta, d)
    assert p_order(c, p) == -1
    fac = [factorial(i) for i in range(top+1)]
    factors = [[fac[j] // (fac[h]*fac[j-p*h]) for h in range(j//p+1)]
               for j in range(q)]
    weights = []
    for n in range(top+1):
        row = [theta[n-k*d]*c**k*fac[n-k*p] for k in range(n//d+1)]
        den = lcm(*(w.denominator for w in row))
        weights.append((den, [int(w*den) for w in row]))
    count = 0
    changed = None
    probe = (0,)*(dim-2) + (2*p, p*(p-1))
    for alpha in combinations_with_replacement(range(q), dim):
        count += 1
        n = sum(alpha)
        af = prod(fac[j] for j in alpha)
        assert p_order(t[n] * (fac[n]//af), p) >= 0, ("parameter", p, alpha)
        if n % 2:
            continue
        poly = [1]
        for j in alpha:
            poly = mul(poly, factors[j])
        den, row = weights[n]
        # The two degree constraints are independent. Zip truncates at the
        # smaller of sum floor(alpha_i/p) and floor(n/(p+1)).
        num = sum(w*b for w, b in zip(row, poly))
        v = p_order(num, p) - p_order(af*den, p)
        assert v >= 0, ("corrected theta", p, alpha, v)
        if alpha == probe:
            changed = Q(num, af*den) + Q(comb(p*d, 2*p), p*p)
    assert count == comb(q+dim-1, dim)
    # Negative controls. Omitting the correction gives a denominator.
    # Changing b by 1 adds binom(pD,2p)/p² at (2p,p(p-1)).
    assert p_order(d*theta[d], p) == -1
    assert changed is not None and p_order(changed, p) == -1
    print(f"p={p}, dimension {dim}: {count} orbits cover {q**dim} coefficients"
          " of each series, both negative controls detected")


# Quadratic arithmetic with (a,b) representing a + b sqrt(5).
def quadratic_mul(x, y):
    a, b = x
    c, d = y
    return a*c + 5*b*d, a*d + b*c


def quadratic_pow(x, n):
    r = (Q(1), Q(0))
    for _ in range(n):
        r = quadratic_mul(r, x)
    return r


def multiply_truncated(a, b):
    z = [(Q(0), Q(0))]*7
    for j in range(7):
        for k in range(7-j):
            r, s = quadratic_mul(a[j], b[k])
            x, y = z[j+k]
            z[j+k] = x+r, y+s
    return z


def check_perturbation():
    # Replace X by X+sqrt(5)Y in the p=5 two-cycle, then restrict to X=0.
    # By evenness and the four Fourier labels the result is
    # theta((1+sqrt(5))Y)^8 * theta(i*(sqrt(5)-1)Y)^8.
    theta, t = duplication(6)
    assert all(p_order(x, 5) >= 0 for x in t)
    product = [(Q(1), Q(0))]+[(Q(0), Q(0))]*6
    for sign in (1, -1):
        f = [quadratic_mul(quadratic_pow((sign, 1), j),
                           (theta[j]*sign**(j//2), 0)) for j in range(7)]
        for _ in range(8):
            product = multiply_truncated(product, f)

    def val(pair):
        return min(p_order(pair[0], 5), Q(1, 2)+p_order(pair[1], 5))

    assert all(val(x) >= 0 for x in product[:6])
    assert val(product[6]) == Q(-1, 2)
    derivative = tuple(x*factorial(6) for x in product[6])
    assert derivative == (0, -564658176)
    assert val(derivative) == Q(1, 2)
    print(f"p=5 weakened modulus: sixth derivative = {derivative[0]} +"
          f" ({derivative[1]}) sqrt(5), valuation 1/2 instead of 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable assertions")
    check_perturbation()
    check_box(3, 8)
    check_box(5, 4)
