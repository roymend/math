"""Finite checks of local combinatorics in the proposed proof.

Independent of the group-diagram programs. All checks below concern
particular combinatorial models only. They cannot certify that an actual
isotopy has such a model, or verify the topological reductions.
"""

from itertools import permutations, product


def require(test, data):
    if not test:
        raise AssertionError(data)


def partial_matchings(ports):
    """Every port goes to a rim (denoted -1 or -2) or another port."""
    if not ports:
        yield ()
        return
    i, *tail = ports
    for rest in partial_matchings(tail):
        for rim in (-1, -2):
            yield ((i, rim),) + rest
    for j, other in enumerate(tail):
        for rest in partial_matchings(tail[:j] + tail[j + 1:]):
            yield ((i, other),) + rest


def check_width():
    """Compare every smoothing with every rim-separating edge cut.

    Four cyclically ordered germs per vertex, up to two vertices. This
    includes abstract networks even if they cannot be drawn on an annulus.
    Components missing every vertex add the same quantity to both maxima.
    """
    totals = []
    for n in (0, 1, 2):
        count = 0
        for edges in partial_matchings(list(range(4 * n))):
            # Put the two rims in the two last slots.
            lower = min(
                sum(part[a // 4] != part[b // 4 if b >= 0 else b]
                    for a, b in edges)
                for part in (p + (0, 1) for p in product((0, 1), repeat=n))
            )
            widths = []
            nxt = {}
            for a, b in edges:
                nxt[a] = b
                if b >= 0:
                    nxt[b] = a
            for choice in product((1, 3), repeat=n):
                # xor 1 joins 01 and 23. xor 3 joins 03 and 12.
                through = 0
                for a, b in edges:
                    if b != -1:
                        continue
                    port = a
                    while port >= 0:
                        port = nxt[port ^ choice[port // 4]]
                    through += port == -2
                widths.append(through)
            require(max(widths) == lower, (edges, widths, lower))
            for k in range(n):
                for i, value in enumerate(widths):
                    delta = value - widths[i ^ (1 << k)]
                    require(delta in (-2, 0, 2), (edges, widths, i, k))
            count += 1
        totals.append(count)
    return totals


def components(edges, degree_one):
    """Pair ends by tracing paths. Add signed seam crossings along a path."""
    nbrs = {}
    for k, (a, b, shift) in enumerate(edges):
        nbrs.setdefault(a, []).append((k, b, shift))
        nbrs.setdefault(b, []).append((k, a, -shift))
    unused = set(range(len(edges)))
    paths, cycles = [], []
    for start in list(degree_one) + list(nbrs):
        current, total, length = start, 0, 0
        while True:
            step = next((x for x in nbrs[current] if x[0] in unused), None)
            if step is None:
                break
            k, current, shift = step
            unused.remove(k)
            total += shift
            length += 1
        if not length:
            continue
        if start == current:
            cycles.append(abs(total))
        else:
            paths.append((start, current, total))
    require(not unused, (unused, edges))
    return sorted(paths), sorted(cycles)


def face_pairing(strands, changes):
    """Resolve the indicated disjoint bands on arcs.

    Each foot is a pair (arc number, coordinate on arc). A switch given
    by flip 0 joins the two left ends and the two right ends. Flip 1
    joins a left end to a right end. Signed shifts do not enter here.
    """
    cuts = [[] for _ in range(strands)]
    edges = []
    for k, (p, q, flip) in enumerate(changes):
        for k2, (arc, x) in enumerate((p, q)):
            cuts[arc].append((x, 2 * strands + 4 * k + 2 * k2))
        m = 2 * strands + 4 * k
        edges += [(m, m + 2 + flip, 0), (m + 1, m + 3 - flip, 0)]
    for i, spots in enumerate(cuts):
        v = 2 * i
        for _, w in sorted(spots):
            edges.append((v, w, 0))
            v = w + 1
        edges.append((v, 2 * i + 1, 0))
    p, c = components(edges, range(2 * strands))
    return tuple((a, b) for a, b, _ in p), len(c)


def check_diagonal():
    """Necessary arc-incidence conditions for the exceptional diagonal.

    At most four initial arcs have feet. Unaffected arcs may be suppressed.
    Compare *individual endpoints*, not just the labels of the three sides.
    A self-pinch is required to create a circle. Whether the circle is
    essential on the moving surface is not asserted by this calculation.
    """
    counts = dict(joins=0, mixed=0)
    n = 4
    original = tuple((2 * k, 2 * k + 1) for k in range(n))
    for labels in product(range(n), repeat=4):
        # Within each arc use the ranks of the four labeled feet.

        for order in permutations(range(4)):
            p, q, r, s = zip(labels, order)
            first, second = {p[0], q[0]}, {r[0], s[0]}
            if len(first) == len(second) == 1:
                continue
            for x, y in product(range(2), repeat=2):
                if (len(first) == 1 and x == 0) or (len(second) == 1 and y == 0):
                    continue
                answer, loops = face_pairing(n, [(p, q, x), (r, s, y)])
                if answer != original:
                    continue
                data = (p, q, r, s, x, y, loops)
                if len(first) == len(second) == 2:
                    require(first == second, data)
                    counts['joins'] += 1
                else:
                    (a, b), (c, d) = ((p, q), (r, s)) if len(first) == 1 else ((r, s), (p, q))
                    touched = [foot[1] for foot in (c, d) if foot[0] == a[0]]
                    require(len(touched) == 1, data)
                    require(min(a[1], b[1]) < touched[0] < max(a[1], b[1]), data)
                    counts['mixed'] += 1
    return counts


def cylinder(d, strips):
    """Saddles between neighboring strands, counted cyclically.

    Each strip is (i, a, b) between i and i+1 mod d, at heights a and b.
    The two sides reconnect like legs. Count the last-to-first seam to
    record the signed turn, with no displacement along the old strands.
    """
    cuts = [[] for _ in range(d)]
    edges = []
    for k, (i, a, b) in enumerate(strips):
        j = (i + 1) % d
        left = 2 * d + 4 * k
        cuts[i].append((a, left))
        cuts[j].append((b, left + 2))
        for end in (0, 1):
            edges.append((left + end, left + 2 + end, int(j == 0)))
    for i, spots in enumerate(cuts):
        require(len({a for a, _ in spots}) == len(spots), (d, strips, i))
        last = i
        for _, first in sorted(spots):
            edges.append((last, first, 0))
            last = first + 1
        edges.append((last, d + i, 0))
    return components(edges, range(2 * d))


def check_cylinder():
    def through(paths, d):
        return sum(i < d <= j for i, j, _ in paths)
    count = 0
    for d in range(2, 11):
        for k in (1, 2, 3):
            for gaps in product(range(d), repeat=k):
                p, c = cylinder(d, [(i, a, a) for a, i in enumerate(gaps)])
                require(through(p, d) <= d - 2, (d, gaps, p, c))
                if k == 1:
                    require(through(p, d) == d - 2 and not c, (d, gaps, p, c))
                if k == 2 and gaps[0] == gaps[1]:
                    p0, _ = cylinder(d, [(gaps[0], 0, 0)])
                    require(p == p0 and c == [0], (d, gaps, p, c))
                count += 1
    tilted = 0
    for t in (-1, 1):
        a, b = (0, 0, 0), (1, -t, t)
        p, c = cylinder(2, [a, b])
        require(p == [(0, 2, t), (1, 3, t)] and not c, (t, p, c))
        for outer in (0, 1):
            for height in (-2, 2):
                extra = (outer, height, height)
                for flags in product((0, 1), repeat=2):
                    moves = [s for s, flag in zip((a, b), flags) if flag]
                    p, c = cylinder(2, moves + [extra])
                    require(through(p, 2) == 0, (t, extra, flags, p, c))
                    tilted += 1
    return count, tilted


if __name__ == "__main__":
    print("Width checks for 0, 1 and 2 events:", check_width())
    print("Two-band arc arrangements passed:", check_diagonal())
    print("Ordered strips and tilted triples passed:", check_cylinder())
