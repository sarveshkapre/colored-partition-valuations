"""Verify the digit-block certificate and the Thue–Morse finite differences."""

from math import comb


def section_matrices(colors, bits, output_degree, input_degree):
    modulus = 2**bits
    zero = (0,) * (output_degree + 1)
    one = (1, *zero[1:])
    y = (0, 1, *zero[2:])
    even, odd = [one, y], [zero, y]
    for powers in (even, odd):
        for _ in range(2, input_degree + bits):
            powers.append((0, *(
                (2 * v - u) % modulus
                for v, u in zip(powers[-1][:-1], powers[-2][:-1], strict=True)
            )))
    numerator = [
        (-1) ** (colors - a) * 2**a * comb(colors, a) % modulus
        for a in range(min(bits, colors + 1))
    ]
    return [
        [
            tuple(
                sum(h * powers[i + a][j] for a, h in enumerate(numerator)) % modulus
                for i in range(input_degree + 1)
            )
            for j in range(output_degree + 1)
        ]
        for powers in (even, odd)
    ]


def apply_digits(vector, matrices, modulus, digits):
    for digit in digits:
        # The matrix accepts the larger degree needed for the first step.
        # Subsequent shorter vectors have an implicit zero tail.
        vector = tuple(
            sum(a * b for a, b in zip(row, vector)) % modulus
            for row in matrices[digit]
        )
    return vector


def check_block_certificate():
    seed_digits = (0, 1, 0, 0, 0, 1)
    block = (0, 1, 1)
    seed_matrix = section_matrices(1023, 24, 12, 12)
    raw = apply_digits((1,), seed_matrix, 2**24, seed_digits)
    assert raw == (0, 12584960, 12582912, 8388608, *(0,) * 9)
    assert all(value % 2 ** (11 + max(0, i - 1)) == 0 for i, value in enumerate(raw))
    normalized = tuple(value // 2048 for value in raw)

    block_matrix = section_matrices(1023, 13, 7, 12)
    y_after_13 = apply_digits((0, 1), block_matrix, 8192, block * 13)
    y_after_14 = apply_digits(y_after_13, block_matrix, 8192, block)
    assert (y_after_13[1], y_after_14[1]) == (6145, 2049)
    assert y_after_14[1] * pow(y_after_13[1], -1, 8192) % 8192 == 4097
    output = apply_digits(normalized, block_matrix, 8192, block * 13)
    assert sum(output) % 8192 == 4097

    # A separate finite instance of the lifting proof at higher precision.
    precision = 20
    large_seed = section_matrices(1023, precision + 11, 16, 16)
    vector = apply_digits((1,), large_seed, 2 ** (precision + 11), seed_digits)
    vector = tuple(value // 2048 for value in vector)
    larger_block = section_matrices(1023, precision, 10, 16)
    for j in range(1, precision + 2 ** (precision - 12)):
        vector = apply_digits(vector, larger_block, 2**precision, block)
        if j >= precision and sum(vector) % 2**precision == 1:
            print(f"Block residues verified, including u_1023(n_{j}) >= {precision}")
            return
    raise AssertionError("No match in a full period beyond the contraction threshold")


def count_from_product(colors, n):
    counts = [comb(2 * colors + i - 1, i) for i in range(n + 1)]
    stride = 2
    while stride <= n:
        factor = [comb(colors + j - 1, j) for j in range(n // stride + 1)]
        counts = [
            sum(counts[i - stride * j] * factor[j] for j in range(i // stride + 1))
            for i in range(n + 1)
        ]
        stride *= 2
    return counts[n]


def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1


def check_finite_difference():
    for s in range(12):
        degree = s + s % 2
        value = s * (s - 1) // 2 + s + degree + 1 - degree.bit_count()
        modulus = 2 ** (value + 2)
        n = 2 ** (s + 2) + 2
        a = pow(n // (n & -n), -1, modulus)
        previous = 1
        for i in range(1, n):
            thue = (-1) ** i.bit_count()
            if thue != previous:
                tail = n - i
                a += (thue - previous) * pow(tail // (tail & -tail), -1, modulus)
            previous = thue
        assert v2((a - 1) % modulus) == value
    count = count_from_product(1023, 34)
    assert v2(count) == 11
    assert v2(count // 2048 - 1) == 13
    print("Twelve finite-difference exponents and the exact value u_1023(34) = 13")


if __name__ == "__main__":
    check_block_certificate()
    check_finite_difference()
