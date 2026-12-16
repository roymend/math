"""Check the five identities in paper II and compare all integers with Lean.

This script uses only the Python standard library. The calculation of the
signed coefficients uses the printed terms alone. The comparison with the
Lean data is a separate check on transcription.
"""
from collections import Counter
import re

from paths import LEAN, papers

DIGITS = "0123456789ABC"


def reflect(n, code):
    def swap(c):
        if c in DIGITS:
            return DIGITS[-DIGITS.index(c) % n]
        return {"H": "L", "L": "H"}.get(c, c)

    return "".join(map(swap, code))


def coefficients(n, terms):
    m = n // 2

    def key(x, y):
        a, b = x
        c, d = y

        def translate(i, j, k, l):
            s, t = sorted(((k - i) % n, (l - i) % n))
            return ((j - i) % n * n + s) * n + t

        return min(translate(a, b, c, d), translate(b, a, c, d),
                   translate(c, d, a, b), translate(d, c, a, b))

    def indices(code):
        result = [DIGITS.index(c) for c in code]
        assert all(i < n for i in result)
        return result

    def linear(token):
        name, values = token[0], indices(token[1:])
        if name == "E":
            return [(1, values)]
        if name == "T":
            i, j, k = values
            return [(1, (i, j)), (1, (i, k)), (-1, (j, k))]
        if name == "D":
            return [(-11, values)] + [(5, (i, i + 1)) for i in range(n)]
        i, = values
        if name == "R":
            return ([(1, (x, y)) for x in range(n) for y in range(x)]
                    + [(m - 1, (i, y)) for y in range(n) if i != y]
                    + [(-m*m, (x, x + 1)) for x in range(n)])
        assert name in ("L", "H")
        return [(1, (i, i + m + int(name == "H"))), (-1, (i + m, i + m + 1))]

    collected = Counter({key((0, 1), (0, 1)): 1})
    for w, code in terms:
        assert w > 0
        if code.startswith("P"):
            i, j, k, l = indices(code[1:])
            collected[key((i, j), (k, l))] += w
            collected[key((i, l), (k, j))] += w
            collected[key((i, k), (j, l))] -= w
        elif code.startswith("M"):
            i, j, k, l = indices(code[1:])
            for a in [(i, j), (k, j), (i, l), (k, l)]:
                collected[key(a, a)] += w
            for a in [(i, k), (j, l)]:
                collected[key(a, a)] -= w
        else:
            middle = next(k for k, c in enumerate(code) if k and c not in DIGITS)
            for t, x in linear(code[:middle]):
                for s, y in linear(code[middle:]):
                    collected[key(x, y)] += w * s * t
    return collected


def lean_data(n):
    name = LEAN / "TensorFrontier" / f"Order{n}.lean"
    raw, pad = name.read_text(encoding="utf-8").split("def pad")

    def token(s):
        t, *args = s.strip().lstrip(".").split()
        if t == "opp":
            return ("H" if args[1] == "true" else "L") + DIGITS[int(args[0])]
        letters = dict(edge="E", dia="D", row="R", tri="T", ptolemy="P", midpoint="M")
        return letters[t] + "".join(DIGITS[int(i)] for i in args)

    terms = []
    for w, x in re.findall(r"\((\d+), (\.[^\n]*?)\)[,\]]", raw):
        if x.startswith(".product"):
            code = "".join(token(s) for s in re.findall(r"\(([^)]+)\)", x))
        else:
            code = token(x)
        terms.append((int(w), code))
    assert len(terms) == raw.count(", .")
    padding = Counter()
    for w, k in re.findall(r"\((\d+), (\d+)\)", pad):
        padding[int(k)] += int(w)
    return terms, padding


def run():
    assert __debug__
    article = papers(2) / "02-odd-cycle-complements.tex"
    data = article.read_text(encoding="utf-8")
    tables = re.findall(r"\\begin\{verbatim\}(.*?)\\end\{verbatim\}", data, re.S)
    assert len(tables) == 5
    for n, table in zip(range(5, 14, 2), tables):
        cells = table.split()
        assert len(cells) % 2 == 0
        terms = []
        for t, w in zip(cells[::2], cells[1::2]):
            terms.extend([(int(w), t), (int(w), reflect(n, t))])
        c = coefficients(n, terms)
        assert c and max(c.values()) < 0
        row = [n, len(terms)//2, len(c), -sum(c.values()), -max(c.values()), -min(c.values())]
        assert "&".join(map(str, row)) + r"\\" in data
        formal_terms, padding = lean_data(n)
        assert Counter(terms) == Counter(formal_terms)
        assert {k: -v for k, v in c.items()} == dict(padding)
        print(f"Order {n} passed with {row[1]} entries and {len(c)} negative coefficients.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run with assertions enabled.")
    run()
