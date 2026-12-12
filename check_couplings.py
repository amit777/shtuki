"""Finite checks for the Frobenius calculations in absolute-shtuki.md.

Run with python3 check_couplings.py. Only built-in Python operations are used.
These calculations test the proposed identities, without compiling Lean.
"""


def is_prime(n):
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            return False
        divisor += 1
    return n >= 2


def pair_key(i, a, j, b):
    # Laurent-free sparse monomials on the four labels 1, 2, 3, 4 mod 5.
    powers = [0] * 4
    powers[i - 1] += a
    powers[j - 1] += b
    return tuple(powers)


def check_pairing(p, depth):
    # For an inert p, project the place labels modulo 5. Keep powers
    # p^0,...,p^depth in each factor, treating each z_i as an indeterminate.
    u = (-p) % 5
    places = range(1, 5)
    lean_terms, paired_terms = {}, {}
    for e in range(1, depth + 1, 2):
        for i in places:
            j = i * pow(u, e, 5) % 5
            for h in range(depth + 1 - e):
                key = pair_key(i, p ** (e + h), j, p ** h)
                lean_terms[key] = (lean_terms.get(key, 0) + 1) % p

    # Expand <F Y, Y> independently by following the two input labels
    # backwards from each common output label.
    for a in range(1, depth + 1, 2):
        for b in range(0, depth + 1, 2):
            for output in places:
                i = output * pow(u, -a, 5) % 5
                j = output * pow(u, -b, 5) % 5
                key = pair_key(i, p ** a, j, p ** b)
                paired_terms[key] = (paired_terms.get(key, 0) + 1) % p
    assert lean_terms == paired_terms

    gradient, odd_powers = {}, {}
    for monomial, coefficient in lean_terms.items():
        for k, exponent in enumerate(monomial):
            if exponent % p:
                powers = list(monomial)
                powers[k] -= 1
                key = (k + 1, tuple(powers))
                gradient[key] = (gradient.get(key, 0) + coefficient * exponent) % p
    for i in places:
        for a in range(1, depth + 1, 2):
            output = i * pow(u, a, 5) % 5
            odd_powers[output, pair_key(i, p ** a, i, 0)] = 1
    assert gradient == odd_powers
    return len(lean_terms)


def check_steps(p, sign, depth):
    # Each exponent j in factors denotes phi^j(xi). Start on the + sheet.
    for start in range(1, 5):
        sheet, place, factors = 1, start, []
        for e in range(1, depth + 1):
            factors = [j + 1 for j in factors]
            if sheet == -1:
                factors.insert(0, 0)
            sheet *= sign
            place = (sign * p * place) % 5
            assert (sheet == -1) == (sign == -1 and e % 2 == 1)
            if sheet == -1:
                assert place == -pow(p, e, 5) * start % 5
                assert factors == list(range(1, e, 2))


def check_average(p, sign, depth):
    # Independent labels (cyclotomic exponent, restriction to K). Use
    # integer multiplicities to avoid rounding when inertia has order two.
    choices = (1, -1) if sign == 0 else (sign,)
    for start in range(1, 5):
        distribution = {(start, 1): 1}
        for e in range(1, depth + 1):
            new = {}
            for (a, sheet), count in distribution.items():
                for s in choices:
                    key = (a * p % 5, sheet * s)
                    new[key] = new.get(key, 0) + count
            distribution = new
            denominator = sum(distribution.values())
            minus = {-a % 5: n for (a, sheet), n in distribution.items() if sheet < 0}
            assert set(minus) <= {-pow(p, e, 5) * start % 5}
            assert 2 * sum(minus.values()) == denominator * (1 - sign ** e)


def main():
    d, q0, depth = 9239, 18480, 9
    assert is_prime(d) and d % q0 == q0 // 2 - 1
    counts = {1: 0, -1: 0}
    terms = 0
    for p in range(2, 101):
        if not is_prime(p) or q0 * d % p == 0:
            continue
        character = pow(p, (d - 1) // 2, d)
        assert character in (1, d - 1)
        sign = 1 if character == 1 else -1
        counts[sign] += 1
        check_steps(p, sign, depth)
        check_average(p, sign, depth)
        if sign == -1:
            terms += check_pairing(p, depth)
    check_average(d, 0, depth)
    print(f"Checked {counts[-1]} inert primes, {counts[1]} split primes and d = {d} through e = {depth}.")
    print(f"Compared {terms} monomials in the inert pairings and checked their gradients.")
    assert pow(23, (d - 1) // 2, d) == d - 1
    assert [pow(-23, e, 5) for e in range(5)] == [1, 2, 4, 3, 1]
    assert sum(1 for j in range(100) if j >= 23 * 3) == 31
    print("At p = 23 the place cycle mod 5 is 1, 2, 4, 3, 1. The sample length is 31.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled")
    main()
