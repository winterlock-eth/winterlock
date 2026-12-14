"""Directly revealed chain starts for independent uniform target-sum encodings.

This calculation ignores intermediate values. It cannot estimate forgery cost.
Run with python3 disclosure.py from formal/flat-owner.
"""

from fractions import Fraction
from itertools import product


def counts(chains, base=16):
    """Coefficients of (1 + x + ... + x^(base-1))^chains."""
    row = [1]
    for _ in range(chains):
        following = [0] * (len(row) + base - 1)
        for total, ways in enumerate(row):
            for digit in range(base):
                following[total + digit] += ways
        row = following
    return row


def means(chains, target, base=16):
    others = counts(chains - 1, base)
    accepted = counts(chains, base)[target]
    # One specified position is zero exactly when the others sum to target.
    p = Fraction(others[target] if target < len(others) else 0, accepted)
    return Fraction(base**chains, accepted), chains * p, chains * (1 - (1 - p)**2)


def check():
    # Exhaust every ordered pair in a small alphabet, including equal encodings.
    for target in range(7):
        words = [w for w in product(range(3), repeat=3) if sum(w) == target]
        pairs = sum(a == 0 or b == 0 for x in words for y in words for a, b in zip(x, y))
        assert means(3, target, 3) == (Fraction(27, len(words)),
                                      Fraction(sum(w.count(0) for w in words), len(words)),
                                      Fraction(pairs, len(words)**2))


if __name__ == "__main__":
    check()
    print("bytes target tries one two steps payload")
    for size, total in [(16, 300), (24, 431), (32, 560)]:
        n = 2 * size
        print(size, total, *(f"{float(x):.3f}" for x in means(n, total)), 15*n-total, (n+1)*size)
