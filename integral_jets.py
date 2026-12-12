"""Exact inert-prime jet comparisons. Run with Python 3.10+.

The comparison, the packing bound, and the CM curve use independent inputs.
Indices follow the four-cycle (1,2,4,3) of multiplication by -3 modulo 5.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod, inf


def valuation(n, p):
    if not n:
        return inf
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vf(n, p):
    """Legendre valuation of n!."""
    v = 0
    while n:
        n //= p
        v += n
    return v


def orbit_degree(nu, p):
    """Degree of the inverse-Frobenius comparison, including infinite tails.

    nu is in cycle order. The odd offsets repeat after lcm(2,len(nu)).
    """
    k = len(nu)
    period = k if k % 2 == 0 else 2 * k
    degree = Q(0)
    for i, a in enumerate(nu):
        if not a:
            continue
        for e in range(1, period, 2):
            b = nu[(i + e) % k]
            size = Q(a, p**e)
            if b == 0:
                degree += size / (1 - Q(1, p**period))
            else:
                while size > b:
                    degree += size - b
                    size /= p**period
    return degree


def edges(nu, p):
    """All odd Frobenius monomials that individually fit in the box."""
    for i, a in enumerate(nu):
        power, e = p, 1
        while power <= a:
            j = (i + e) % len(nu)
            if nu[j] >= 1 + (power if i == j else 0):
                yield i, j, power
            power *= p * p
            e += 2


def packing(nu, p):
    """Maximize (p-1) times the cost by exact enumeration.

    Return the cost, the number of maximizers, and one unused capacity vector.
    The method is for small boxes and is independent of the theta coefficients.
    """
    arcs = tuple(edges(nu, p))

    def search(index, left):
        if index == len(arcs):
            return 0, 1, left
        i, j, power = arcs[index]
        cap = left[i] // (power + 1) if i == j else min(left[i] // power, left[j])
        best, count, residual = -1, 0, None
        for m in range(cap + 1):
            rest = list(left)
            rest[i] -= m * power
            rest[j] -= m
            tail, ways, unused = search(index + 1, tuple(rest))
            score = tail + (p - 2) * m + (p - 1) * vf(m, p)
            if score > best:
                best, count, residual = score, ways, unused
            elif score == best:
                count += ways
        return best, count, residual

    score, count, left = search(0, tuple(nu))
    return Q(score, p - 1), count, left


def bound(nu, p):
    cost, count, unused = packing(nu, p)
    baseline = sum(vf(a, p) for a in nu) - Q(sum(nu), p * p - 1)
    return baseline - cost, count == 1 and not any(unused)


def first_box(nu, p):
    """Exact exponent on one cycle when all orders are below p².

    Try every possible incoming count at position 0. A state records the
    largest number of monomials so far, given the outgoing count. Close
    the cycle by requiring the last output to equal the first input.
    """
    if not nu or not all(0 <= a < p*p for a in nu):
        raise ValueError("need one nonempty cycle of orders below p²")
    maximum = 0
    for start in range(min(nu[-1] // p, nu[0]) + 1):
        states = {start: 0}
        for a in nu:
            next_states = {}
            for incoming, total in states.items():
                for outgoing in range((a - incoming) // p + 1):
                    next_states[outgoing] = max(
                        next_states.get(outgoing, 0), total + outgoing)
            states = next_states
        maximum = max(maximum, states.get(start, 0))
    return sum(a // p for a in nu) - maximum


def cm_derivatives(limit):
    """Invariant derivatives at the rational half-period of Y²=X³-35X-98.

    x(z)=wp(t+z)-7, g=-log(theta), h=wp'(t+z)/2. Taylor derivatives,
    not power series coefficients, are stored throughout.
    """
    x = [0] * (limit + 2)
    for n in range(0, limit, 2):
        x[n + 2] = 224 * (n == 0) + 84 * x[n] + 6 * sum(
            comb(n, k) * x[k] * x[n-k] for k in range(2, n, 2))
    g = [0] * (limit + 1)
    if limit >= 2:
        g[2] = 8
    for n in range(4, limit + 1, 2):
        g[n] = x[n - 2]
    h = [x[n + 1] // 2 for n in range(limit + 1)]
    assert all(x[n + 1] % 2 == 0 for n in range(limit + 1))
    return g, h


def multiindices(total, dim):
    if dim == 1:
        yield (total,)
    else:
        for a in range(total + 1):
            for rest in multiindices(total - a, dim - 1):
                yield (a,) + rest


def subtract(nu, alpha):
    return tuple(a - b for a, b in zip(nu, alpha))


def binomial(nu, alpha):
    return prod(comb(a, b) for a, b in zip(nu, alpha))


class CMJets:
    """Full CM theta jet lattice for K=Q(sqrt(-7)), q=5.

    Use the p-unit rescaling z -> 5z. Fourier projection replaces the five
    formal parameters by five integral generators b_j with integer jets.
    No Frobenius, prime-sum or packing rule enters the derivative computation.
    """
    labels = (1, 2, 4, 3)

    def __init__(self, limit):
        self.g, self.h = cm_derivatives(limit)
        self.theta_cache = {(0, 0, 0, 0): 1}
        self.cache = {}
        self.boxes = {}

    def weight(self, nu):
        return sum(i * a for i, a in zip(self.labels, nu)) % 5

    def slices(self, nu, odd, residue):
        key = (nu, odd, residue)
        if key not in self.boxes:
            self.boxes[key] = [
                (subtract(nu, a), sum(a), binomial(nu, a))
                for a in product(*(range(b + 1) for b in nu))
                if sum(a) % 2 == odd and self.weight(a) == residue
            ]
        return self.boxes[key]

    def theta(self, nu):
        """Derivative of the section itself, by differentiating exp(log F)."""
        if nu in self.theta_cache:
            return self.theta_cache[nu]
        if sum(nu) % 2 or self.weight(nu):
            return 0
        # dF = F d(log F). Use the largest direction to shrink the box.
        i = nu.index(max(nu))
        lower = list(nu)
        lower[i] -= 1
        total = -25 * sum(
            b * self.g[n + 1] * self.theta(rest)
            for rest, n, b in self.slices(tuple(lower), 1, -self.labels[i] % 5)
        )
        self.theta_cache[nu] = total
        return total

    def jet(self, nu, factors):
        """D^nu(theta product * b_{j_1} ... b_{j_r}) at zero."""
        if not factors:
            return self.theta(nu)
        if (len(factors) + 2 * factors.count(0) > sum(nu)
                or (sum(nu) - len(factors)) % 2
                or sum(factors) % 5 != self.weight(nu)):
            return 0
        key = nu, factors
        if key not in self.cache:
            j, tail = factors[0], factors[1:]
            self.cache[key] = sum(
                b * self.h[n] * self.jet(rest, tail)
                for rest, n, b in self.slices(nu, 1, j))
        return self.cache[key]

    def minimum(self, nu, p):
        """Exhaust the finite jet space, independent of any predicted bound."""
        best, witness = inf, None
        for m in range(sum(nu) % 2, sum(nu) + 1, 2):
            for powers in multiindices(m, 5):
                if m + 2 * powers[0] > sum(nu):
                    continue
                if sum(i * a for i, a in enumerate(powers)) % 5 != self.weight(nu):
                    continue
                factors = tuple(i for i, a in enumerate(powers) for _ in range(a))
                v = valuation(self.jet(nu, factors), p)
                if v < best:
                    best, witness = v, powers
                    if v == 0:  # All entries here are rational integers.
                        return best, witness
        return best, witness


def examples():
    curve = CMJets(200)
    print("p   multi-index        degree   bound   forced   section")
    for p in (3, 13):
        indices = [(p,1,0,0), (p*p,p,0,0), (p,p+1,1,0), (2*p,p+2,1,0)]
        if p == 3:
            indices += [(27,0,0,1), (54,0,0,2), (81,0,0,3),
                        (3,3,3,3), (4,4,4,4), (6,0,0,0)]
        for nu in indices:
            lower, forced = bound(nu, p)
            v = valuation(curve.theta(nu), p)
            assert v >= lower and (not forced or v == lower)
            print(f"{p:<3} {str(nu):<18} {str(orbit_degree(nu,p)):<8}"
                  f" {str(lower):<8}{str(forced):<9}{v}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled")
    examples()
