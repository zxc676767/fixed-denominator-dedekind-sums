"""Exact finite checks for Dedekind sums, midpoint prices and short vectors."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, log


def euclid(a, n):
    """Return canonical digits and (q, a*q-n*p) for preceding convergents p/q."""
    dividend, remainder = n, a
    p, previous_p = 0, 1
    q, previous_q = 1, 0
    digits, vectors = [], []
    while remainder:
        b, next_remainder = divmod(dividend, remainder)
        v = a * q - n * p
        if abs(v) != remainder or gcd(q, p) != 1:
            raise AssertionError((a, n, p, q, v, remainder))
        h = q * abs(v)
        if not (b * h <= n < (b + 2) * h):
            raise AssertionError((a, n, b, q, v))
        digits.append(b)
        vectors.append((q, v))
        dividend, remainder = remainder, next_remainder
        previous_p, p = p, b * p + previous_p
        previous_q, q = q, b * q + previous_q
    if (p, q) != (a, n) or len(set(vectors)) != len(vectors):
        raise AssertionError((a, n, digits, vectors))
    return digits, vectors


def scaled_bhk(a, n, digits):
    """Compute 12*n*s(a,n) by Barkan--Hickerson--Knuth."""
    alternating = sum(digits[::2]) - sum(digits[1::2])
    correction = 3 if len(digits) % 2 else 1
    return n * (alternating - correction) + a + pow(a, -1, n)


def check_payoff(a, n, predicted):
    sawtooth_product = 0
    midpoint_product = 0
    for j in range(n):
        residue = (a * j) % n
        if j:
            # 2*n times each sawtooth value at nonzero residues.
            sawtooth_product += (2 * j - n) * (2 * residue - n)
        midpoint_product += (2 * j + 1) * (2 * residue + 1)
    # sawtooth_product/(4*n**2) is s(a,n).
    if predicted * n != 3 * sawtooth_product:
        raise AssertionError(("sawtooth", a, n, predicted))
    # midpoint_product/(4*n**3) is the empirical price of the payoff U*V.
    if 3 * (midpoint_product - n**3) != predicted * n + 3 * n * (n - 1):
        raise AssertionError(("midpoint", a, n))


def direct_vectors(a, n, bound):
    """Enumerate lattice-primitive (u,v) with u>0 and 0<u*abs(v)<=bound<n."""
    out = set()
    for u in range(1, bound + 1):
        r = a * u % n
        for v in (r, r - n):
            if 0 < u * abs(v) <= bound and gcd(u, (a * u - v) // n) == 1:
                out.add((u, v))
    return out


def check_collisions(n, vectors, bound):
    total = 0
    for (u, v), (w, z) in combinations(vectors, 2):
        d = gcd(n, gcd(u, w))
        m = n // d
        if v % d or z % d:
            raise AssertionError(("common divisor", n, d, u, v, w, z))
        left = (u // d) * (z // d)
        right = (w // d) * (v // d)
        det = abs(left - right)
        k, rem = divmod(det, m)
        small = min(abs(left), abs(right))
        if k == 0 or rem or k * small * m * d**4 > 2 * bound**2:
            raise AssertionError(("collision", n, d, u, v, w, z))
        total += 1
    return total


def mobius(n):
    if n == 1:
        return 1
    p = 2
    sign = 1
    while p * p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


def totient(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))


def short_count(n, bound):
    """Möbius inversion in the lattice, counting over all unit multipliers."""
    total = 0
    for k in range(1, isqrt(bound) + 1):
        limit = bound // (k * k)
        for g in range(1, isqrt(limit) + 1):
            if n % g:
                continue
            m = n // g
            cap = limit // (g * g)
            pairs = sum(
                gcd(i * j, m) == 1
                for i in range(1, cap + 1)
                for j in range(1, cap // i + 1)
            )
            total += 2 * mobius(k) * (totient(n) // totient(m)) * pairs
    return total


def check_local_factors():
    cases = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for e in range(1, 11):
            # X=p**(-z). For a common p-valuation i<e the weight is
            # p**i * X**(2*i) * (1-X)**2. At i=e there is no unit sieve.
            degree = 2 * e
            coeff = [0] * (degree + 1)
            for i in range(e):
                weight = p**i
                coeff[2 * i] += weight
                coeff[2 * i + 1] -= 2 * weight
                coeff[2 * i + 2] += weight
            coeff[degree] += p**e - p**(e - 1)
            # Clear p**degree at X=1/p. The second sum is X*dH/dX,
            # whose vanishing is equivalent to dH/dz=0.
            scaled = [c * p**(degree - j) for j, c in enumerate(coeff)]
            if sum(scaled) != (p - 1) * p**(degree - 1):
                raise AssertionError(("local value", p, e))
            if sum(j * c for j, c in enumerate(scaled)) != 0:
                raise AssertionError(("local derivative", p, e))
            cases += 1
    return cases


def audit(limit):
    pair_count = collisions = 0
    for n in range(2, limit + 1):
        small = isqrt((n - 1) // 2)
        count = 0
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            pair_count += 1
            digits, convergents = euclid(a, n)
            scaled = scaled_bhk(a, n, digits)
            check_payoff(a, n, scaled)
            trimmed = sum(digits) - max(digits)
            if abs(scaled - n * (sum(digits[::2]) - sum(digits[1::2]))) > 5 * n:
                raise AssertionError(("alternating sum", a, n))
            if abs(abs(scaled) - n * sum(digits)) > n * (2 * trimmed + 5):
                raise AssertionError(("trimmed inequality", a, n))
            bound = n // 3
            short = direct_vectors(a, n, bound)
            selected = {(u, v) for u, v in convergents if u * abs(v) <= bound}
            if selected != short:
                raise AssertionError(("short convergents", a, n, selected, short))
            collisions += check_collisions(n, short, bound)
            sparse_count = sum(u * abs(v) <= small for u, v in short)
            if sparse_count > 1:
                raise AssertionError(("determinant cutoff", a, n))
            count += sparse_count
        if count != short_count(n, small):
            raise AssertionError(("Mobius count", n, small, count))
    return pair_count, collisions


def sample(n):
    units = scaled_total = trimmed_total = 0
    for a in range(1, n):
        if gcd(a, n) == 1:
            digits, _ = euclid(a, n)
            units += 1
            scaled_total += abs(scaled_bhk(a, n, digits))
            trimmed_total += sum(digits) - max(digits)
    mean = Fraction(scaled_total, n * units)
    trimmed = Fraction(trimmed_total, units)
    print(f"{n:7}  {units:7}  {str(mean):>20}  {float(mean)/log(n)**2:.8f}  {trimmed}")


if __name__ == "__main__":
    limit = 192
    checked, collisions = audit(limit)
    print(f"Checked {checked} coprime pairs, all denominators 2..{limit}.")
    print(f"Checked {collisions} pairs of short directions with both products <= N/3.")
    print(f"Checked {check_local_factors()} prime-power factors at z=1, including derivatives.")
    print("      N   phi(N)           mean |12s|   mean/log(N)^2   mean trimmed sum")
    for denominator in (49, 343, 2**12, 7**4, 10_007, 7**5, 2**16):
        sample(denominator)
