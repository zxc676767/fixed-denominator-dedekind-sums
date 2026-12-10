"""Seeded fixed-denominator experiment. All numerators come from reduced residue classes."""

from argparse import ArgumentParser
from math import atan, log, pi, sqrt
from random import Random
from statistics import mean, stdev


def statistics_for(a, q, threshold):
    dividend, remainder = q, a
    old_den, den = 0, 1
    sign = 1
    alternating = count = 0
    while remainder:
        digit, next_rem = divmod(dividend, remainder)
        count += digit > threshold
        alternating += sign * digit
        sign = -sign
        old_den, den = den, digit * den + old_den
        dividend, remainder = remainder, next_rem
    # At termination sign = (-1)^r, and a*q_(r-1) = (-1)^(r-1) mod q.
    inverse = old_den if sign == -1 else q - old_den
    if a * inverse % q != 1:
        raise ArithmeticError("Convergent determinant disagrees with modular inversion")
    scaled_sum = alternating + (a + inverse) / q - (3 if sign == -1 else 1)
    return count * (count - 1), abs(pi * scaled_sum / (6 * log(q))) <= 1


def sample(exponent, draws, seed):
    q = 7**exponent
    rng = Random(seed + exponent)
    pairs, central = [], 0
    for _ in range(draws):
        a = rng.randrange(1, q)
        while a % 7 == 0:
            a = rng.randrange(1, q)
        pair, hit = statistics_for(a, q, log(q))
        pairs.append(pair)
        central += hit
    return central / draws, mean(pairs), stdev(pairs) / sqrt(draws)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--draws", type=int, default=6000)
    parser.add_argument("--seed", type=int, default=20261203)
    parser.add_argument("exponents", nargs="*", type=int, default=[32, 128, 512])
    opts = parser.parse_args()
    if opts.draws < 2 or min(opts.exponents) < 1:
        parser.error("Need at least two observations and positive exponents")
    print("m    center_probability    factorial_moment_2    its_standard_error")
    for m in opts.exponents:
        c, moment, err = sample(m, opts.draws, opts.seed)
        print(f"{m:3}  {c:18.5f}  {moment:18.5f}  {err:18.5f}")
    print(f"limiting values: {2 * atan(1) / pi:.5f}, {(12 / pi**2)**2:.5f}")
