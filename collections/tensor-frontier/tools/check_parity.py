"""Reproduce finite checks in papers XVI and XVII with integer and rational arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import re

from paths import papers


def bits(n):
    return product((0, 1), repeat=n)


def changes(w):
    return sum(x != y for x, y in zip(w, w[1:] + w[:1]))


def rounding(n):
    counts = Counter()
    for x in range(2 if n == 6 else 1):
        for w in bits(n):
            if n == 6:
                cost = min(sum(w[j] != b for j in (1, 2, 4, 5)) + 2 * (b != x)
                           for b in (0, 1))
                diff = changes(w) + (w[0] != x) + (w[3] != x) - cost
            else:
                diff = changes(w) - min(sum(j != b for j in w) for b in (0, 1))
            assert 0 <= diff <= 6
            counts[diff] += 1
    return [counts[i] for i in range(7)]


def run():
    article = papers(16) / "16-parity-and-cuts.tex"
    src = article.read_text(encoding="utf-8")
    for n, label in [(4, "square"), (6, "six-cycle with pin bit")]:
        freq = rounding(n)
        assert r"\text{" + label + "}&" + "&".join(map(str, freq)) in src
        assert sum(freq) == (16 if n == 4 else 128)
    table = [tuple(map(int, r)) for r in re.findall(
        r"^(?:Input|Square)[^&\n]+ & (\d) & (\d) & (\d) & (\d)", src, re.M)]
    assert len(table) == 6
    row, col = [table[0]] * 2 + [table[1]] * 2, table[2:]
    assert all(sorted(r) == [1, 2, 4, 5] for r in row)
    assert all(sorted(r) == [0, 1, 2, 3] for r in col)
    masks = ["".join(str((row[i][j] ^ col[j][i]) % 2) for i in range(4))
             for j in range(4)]
    assert masks == ["0000", "1100", "1010", "0110"]
    for x in bits(4):
        best = max(sum(x[i] ^ y[j] ^ int(masks[j][i]) for j in range(4) for i in range(4))
                   for y in bits(4))
        assert best == 10 + 2 * (sum(x) % 2)
    print("All 144 cycle cases and all 256 pairs of adjusted four-bit words passed.")

    parity_low = (1 + 500 * Q(1, 250000)) / 2
    parity_high = 1 - Q(1, 1000)
    assert (parity_low, parity_high) == (Q("0.501"), Q("0.999"))
    low, high = 210 + 2 * parity_low, 210 + 2 * parity_high
    assert (low, high) == (Q("211.002"), Q("211.998"))
    cut = Q("211.5")
    assert Q(2115000, 10031) * Q(10031, 10000) == cut
    assert Q(211500, 1001) * Q(1001, 1000) == cut
    assert low + (low + 30 * 144) / 10000 == Q("211.4551002") < cut
    assert high - (high + 30 * 144) / 10000 == Q("211.5448002") > cut
    assert low + low / 1000 == Q("211.213002") < cut
    assert high - high / 1000 == Q("211.786002") > cut
    assert (138 + 2 * parity_high) > (138 + 2 * parity_low) * (Q(152, 151) - Q(1, 10000))
    print("Rational checks on the two thresholds and the conditional six-checker ratio passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run with assertions enabled.")
    run()
