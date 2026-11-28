"""Reconstruct coefficients independently from xD' = D x(log D)' over the integers."""
from verify_6_5 import count_from_product
from verify_6_6 import partition_prefix

def coefficients(base, colors, limit):
    log_terms = [0] * (limit + 1)
    for n in range(1, limit + 1):
        unit, contribution = n, base
        while unit % base == 0:
            unit //= base
            contribution *= base
        log_terms[n] = colors * contribution
    counts = [1]
    for n in range(1, limit + 1):
        numerator = sum(log_terms[j] * counts[n-j] for j in range(1, n+1))
        quotient, rem = divmod(numerator, n)
        if rem:
            raise ArithmeticError("Series recurrence lost integrality")
        counts.append(quotient)
    return counts

def v2(x):
    return None if not x else (abs(x) & -abs(x)).bit_length() - 1

def signed_check():
    for m in (-1, -2, -3, -4, -5, -7, -8, -10, -15, -16):
        seq = coefficients(4, m, 128)
        for n in range(1, len(seq)):
            h = v2(n)
            if m % 8 == 6:  # initial divisibility in the exceptional class
                if h and h % 2 == 0:
                    assert seq[n] % 32 == 0
                continue
            if m % 4 == 0:
                expected = v2(m) + 2 - h % 2
            elif m % 2 == 0:
                expected = 2 if h % 2 else 3 if not h else 4
            elif h % 4 == 3:
                expected = None if m == -1 else v2(m + 1) + 1
            else:
                expected = (2, 1, 1)[h % 4]
            assert v2(seq[n]) == expected

if __name__ == "__main__":
    seq = coefficients(2, 1023, 418)
    for n in (34, 418):
        assert seq[n] == count_from_product(1023, n)
    for k, m in ((2, 3), (3, 5), (4, 6), (4, 10), (4, 15), (8, 24), (9, 6)):
        expected = partition_prefix(k, m, 160, 2**36)
        assert [c % 2**36 for c in coefficients(k, m, 160)] == expected
    signed_check()
    print("Integer logarithmic derivative reproduced both full binary counterexample counts.")
    print("Seven independently reconstructed products agreed through index 160.")
    print("Ten signed base-four parameter samples checked through index 128.")
