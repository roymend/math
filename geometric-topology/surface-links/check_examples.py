"""Finite checks for the worked examples and two combinatorial arguments.

Run with Python 3.10 or later, using only the standard library. The tests do
not decide isotopy of input triangulations or certify the general theorems.
"""
from fractions import Fraction
from functools import reduce
from itertools import product
from operator import xor


def rooted_shape(tree, vertex, parent=None):
    return tuple(sorted(rooted_shape(tree, child, vertex)
                        for child in tree[vertex] if child != parent))


def larger_trees(trees):
    """Attach one leaf in all ways. Use the least rooted shape to deduplicate."""
    found = {}
    for tree in trees:
        for v in range(len(tree)):
            new = [row.copy() for row in tree] + [[v]]
            new[v].append(len(tree))
            key = min(rooted_shape(new, u) for u in range(len(new)))
            found.setdefault(key, new)
    return list(found.values())


def pairings(row):
    """Partial matchings among the edge ends at one incidence-tree vertex."""
    if not row:
        yield ()
        return
    head, *tail = row
    yield from pairings(tail)
    for i, other in enumerate(tail):
        for rest in pairings(tail[:i] + tail[i+1:]):
            yield ((head, other),) + rest


def check_paths():
    # A pairing represents a product factor. Unmatched ends carry an affine
    # constraint. This tests connected trees of paired tori without extra rims.
    trees = [[[]]]
    count = 0
    shapes = 0
    for n, expected in enumerate([1, 1, 2, 3, 6, 11, 23, 47], start=2):
        trees = larger_trees(trees)
        assert len(trees) == expected
        shapes += len(trees)
        for tree in trees:
            for matches in product(*(pairings(row) for row in tree)):
                adj = {(v, w): [(w, v)] for v, row in enumerate(tree) for w in row}
                for v, matching in enumerate(matches):
                    for a, b in matching:
                        adj[v, a].append((v, b))
                        adj[v, b].append((v, a))
                unused = set(adj)
                while unused:
                    todo = [unused.pop()]
                    degrees = []
                    while todo:
                        v = todo.pop()
                        degrees.append(len(adj[v]))
                        for w in adj[v]:
                            if w in unused:
                                unused.remove(w)
                                todo.append(w)
                    assert all(d in (1, 2) for d in degrees) and degrees.count(1) == 2
                count += 1
    # One isolated unpaired boundary has two constraints. A product with
    # two unpaired boundaries has one equation and two prescribed ends.
    assert (shapes, count) == (94, 11319)
    print(f"II, Lemma 10.1: {shapes} tree shapes and {count} partial pairings")


def partitions(n):
    """Generate partitions by inserting the greatest element exactly once."""
    if n == 0:
        yield ()
    else:
        for p in partitions(n-1):
            yield p + ((n-1,),)
            for i, block in enumerate(p):
                yield p[:i] + (block + (n-1,),) + p[i+1:]


def check_blocks():
    # Model each integral block by independent unit vectors followed by
    # minus their sum. Test all 0/1 coefficient vectors modulo two by XOR.
    total = 0
    for n, bell in enumerate([1, 2, 5, 15, 52, 203, 877, 4140], start=1):
        count = 0
        for blocks in partitions(n):
            images = [0] * n
            bit = 1
            for block in blocks:
                for index in block[:-1]:
                    images[index] = bit
                    images[block[-1]] ^= bit
                    bit <<= 1
            relation = [mask for mask in range(1 << n)
                        if reduce(xor, (images[i] for i in range(n) if mask & (1 << i)), 0) == 0]
            assert len(relation) == 1 << len(blocks)
            patterns = {}
            for index in range(n):
                signature = tuple((m >> index) & 1 for m in relation)
                patterns.setdefault(signature, []).append(index)
            assert set(map(tuple, patterns.values())) == set(blocks)
            count += 1
        assert count == bell
        total += count
    print(f"IV, Proposition 5.1: {total} partitions on up to eight boundary components")


def mul(left, right):
    a, b, c, d = left
    x, y, z, w = right
    return a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w


def check_tori():
    identity = (1, 0, 0, 1)
    both = {identity, tuple(-x for x in identity)}
    matrices = [(a, b, c, d) for a, b, c, d in product(range(-8, 9), repeat=4)
                if a*d - b*c == 1]
    assert {(a, b, c, d) for a, b, c, d in matrices if b == c == 0} == both
    for j in [(1, 0, 0, -1), (1, 1, 0, -1)]:
        assert mul(j, j) == identity
        assert {m for m in matrices if mul(m, j) == mul(j, m)} == both
    swap = (0, 1, 1, 0)
    common = (1, 0, 0, -1)
    solid = {m for m in matrices if m[2] == 0}
    assert solid & {mul(swap, mul(m, swap)) for m in solid} == both
    assert {mul(common, mul(m, common)) for m in solid} == solid
    # Signed rows (k, 1) up to the two permitted domain and target signs.
    for k, other in product(range(-8, 9), repeat=2):
        same = any((a*b*k, a*b) == (other, 1) for a, b in product([-1, 1], repeat=2))
        assert same == (k == other)
    print(f"II and IV: {len(matrices)} determinant-one matrices with entries from -8 to 8")


def check_rectangles():
    # On y=0 the two halves of the bent disk satisfy x=3*(1-|z|).
    # Walk up at x=1 and down at x=-1. The horizontal edges are at |z|=2.
    intersections = []
    for x, direction in [(1, 1), (-1, -1)]:
        events = [(Fraction(0), "a" if direction > 0 else "A")]
        for side in (-1, 1):
            z = side * (1 - Fraction(x, 3))
            if 0 < side*z < 1:
                events.append((z, "b" if side*direction < 0 else "B"))
        intersections.extend(sorted(events, reverse=direction < 0))
    assert [z for z, _ in intersections] == [Fraction(-2, 3), 0, Fraction(2, 3), 0]
    word = "".join(c for _, c in intersections)
    assert word == "baBA"
    assert all(a != b.swapcase() for a, b in zip(word, word[1:]))
    print("III, Section 2: signed crossings give b a b^(-1) a^(-1)")


def check_circle_diagram():
    # The centers of the projected disks are an equilateral triangle.
    # If a is the half-angle of the arc in one disk, 30 < a < 60 implies
    # -a < 60-a < a < 60+a < 360-a. Compare squared cosines over Q.
    assert Fraction(1, 4) < Fraction(57, 91)**2 < Fraction(3, 4)
    crossings = "abab"
    heights = {"a": -1, "b": 1}
    levels = [-2, 2, -2, 2, -2]
    inside = set()
    word = ""
    for curve, start, end in zip(crossings, levels, levels[1:]):
        inside.symmetric_difference_update({curve})
        events = [(Fraction(heights[c] - start, end - start), c) for c in inside]
        for time, disk in sorted(events):
            assert 0 < time < 1
            word += disk if start < end else disk.upper()
    assert word == "aBAb" and not inside
    assert all(a != b.swapcase() for a, b in zip(word, word[1:]))
    print("III, circular diagram: signed crossings give a b^(-1) a^(-1) b")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    check_tori()
    check_rectangles()
    check_circle_diagram()
    check_paths()
    check_blocks()
