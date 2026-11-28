from functools import cache
from math import comb


def valuation(n, p):
    assert n > 0
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def partition_prefix(k, m, last, modulus):
    counts = [comb(k * m + n - 1, n) % modulus for n in range(last + 1)]
    stride = k
    colors = (k - 1) * m
    while stride <= last:
        factor = [comb(colors + j - 1, j) % modulus for j in range(last // stride + 1)]
        counts = [
            sum(counts[n - stride * j] * factor[j] for j in range(n // stride + 1)) % modulus
            for n in range(last + 1)
        ]
        stride *= k
    return counts


@cache
def section_coefficient(ell, digit, degree):
    # The section of y^ell is y^ell times the section of (1+x)^ell.
    # Replace x by 1 - 1/y in the latter polynomial.
    deficit = ell - degree
    if deficit < 0:
        return 0
    weight = -1 if deficit % 2 else 1
    return weight * sum(
        comb(ell, 2 * j + digit) * comb(j, deficit)
        for j in range(deficit, (ell - digit) // 2 + 1)
    )


@cache
def section_matrix(exponent, digit, bits):
    modulus = 2**bits
    cap = (bits + 1) // 2
    numerator = [
        (-1)**(exponent - a) * 2**a * comb(exponent, a) % modulus
        for a in range(min(exponent, bits - 1) + 1)
    ]
    return tuple(
        tuple(
            sum(value * section_coefficient(i + a, digit, j)
                for a, value in enumerate(numerator)) % modulus
            for i in range(cap + 1)
        )
        for j in range(cap + 1)
    )


def step(coefficients, exponent, digit, bits):
    return tuple(
        sum(a * b for a, b in zip(row, coefficients)) % (2**bits)
        for row in section_matrix(exponent, digit, bits)
    )


def section_prefix(m, index, length, bits):
    coefficients = (1,)
    for position in range(length):
        exponent = m if position % 2 else 2 * m
        coefficients = step(coefficients, exponent, (index >> position) & 1, bits)
    return coefficients


def seed_index(m):
    return 48 if m % 16 == 6 else 12


def lift(m, target):
    bits = target + 6
    index = seed_index(m)
    length = index.bit_length()
    coefficients = section_prefix(m, index, length, bits)
    for scale in range(5, target - 1):
        assert coefficients[0] == 0
        assert coefficients[1] % (2**(scale + 1)) == 0
        assert coefficients[2] % (2**(scale + 2)) == 2**(scale + 1)
        assert coefficients[3] % (2**(scale + 3)) == 0
        digit = int((coefficients[1] // 2**scale) % 4 == 0)
        index += digit << length
        coefficients = step(coefficients, m if length % 2 else 2 * m, digit, bits)
        length += 1
    assert sum(coefficients) % 2**target == 0
    return index, length


def main():
    for m in range(6, 256, 8):
        index = seed_index(m)
        c0, c1, c2, c3, c4, c5 = section_prefix(m, index, index.bit_length(), 9)
        assert c0 == c1 % 64 == c3 % 256 == c4 % 256 == c5 == 0
        assert c2 % 128 == 64
    print('32 seed count residues agree with the Lean certificate')

    for m in range(1, 33):
        counts = partition_prefix(4, m, 256, 2**20)
        for n, count in enumerate(counts[1:], 1):
            h = valuation(n, 2)
            section = section_prefix(m, n, n.bit_length(), 9)
            assert sum(section) % 512 == count % 512
            if m % 2:
                expected = [2, 1, 1, valuation(m + 1, 2) + 1][h % 4]
            elif m % 4 == 0:
                expected = valuation(m, 2) + 2 - h % 2
            elif h % 2:
                expected = 2
            elif h == 0:
                expected = 3
            elif m % 8 == 2:
                expected = 4
            else:
                assert count % 32 == 0
                continue
            assert valuation(count, 2) == expected
    print('8,192 section checks against direct partitions and valuation tests')

    for p, a, m in [(2, 3, 8), (2, 3, 24), (3, 2, 3), (3, 2, 6),
                    (3, 3, 9), (5, 2, 5), (5, 2, 10), (5, 3, 25), (7, 1, 1)]:
        s = valuation(m, p)
        counts = partition_prefix(p**a, m, 256, p**(s + a + 1))
        for n, count in enumerate(counts[1:], 1):
            assert valuation(count, p) == s + a - valuation(n, p) % a
    print('2,304 prime-power valuation checks')

    for m in [6, 14, 22, 30, 254, 262, 270]:
        small, _ = lift(m, 8)
        assert partition_prefix(4, m, small, 256)[small] == 0
        witness, length = lift(m, 40)
        section = section_prefix(m, witness, length, 40)
        assert sum(section) % 2**40 == 0
        print(f'm={m}, 2^8 witness n={small}, 2^40 witness n={witness}')


if __name__ == '__main__':
    main()
