"""Check signed-axis rotations against even permutations and the optimizer against reflection descent."""

from itertools import permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_dynkin import (ma, _canonical_product, _dot, _mv, _reflection_candidates,
                        _signed_optimum, optimum, optimum_mixed)


def signed_length(w):
    seen = set()
    length = len(w)
    for i in range(len(w)):
        if i in seen:
            continue
        positive = True
        while i not in seen:
            seen.add(i)
            if w[i] < 0:
                positive = not positive
            i = abs(w[i]) - 1
        length -= positive
    return length


def signed_interval(c):
    n = len(c)
    for p in permutations(range(1, n + 1)):
        for bits in product((1, -1), repeat=n-1):
            signs = bits + ((-1)**bits.count(-1),)
            w = tuple(i * s for i, s in zip(p, signs))
            inv = [0]*n
            for j, a in enumerate(w, 1):
                inv[abs(a) - 1] = j if a > 0 else -j
            other = tuple(inv[a-1] if a > 0 else -inv[-a-1] for a in c)
            if signed_length(w) + signed_length(other) == n:
                yield w


def signed_check(rng):
    tests = 0
    for n, count in ((4, 50), (5, 182), (6, 672)):
        for trial in range(4):
            order = rng.sample(range(n), n)
            c = _canonical_product(order, True)
            interval = list(signed_interval(c))
            assert len(interval) == count
            source = [2**(7*i) for i in range(n)]
            images = set()
            for w in interval:
                image = [0]*n
                for x, j in zip(source, w):
                    image[abs(j)-1] = x if j > 0 else -x
                images.add(tuple(image))
            # Each image is the unique optimum with itself as the objective.
            for target in images:
                assert tuple(_signed_optimum(c, source, target, True)) == target
                tests += 1
            for _ in range(8):
                target = [rng.randrange(-25, 26) for _ in range(n)]
                image = tuple(_signed_optimum(c, source, target, True))
                assert image in images and _dot(image, target) == max(_dot(x, target) for x in images)
                tests += 1
    print('Signed permutation checks', tests, 'OK')


def arrows(n, kind):
    if kind == 'A':
        return [(i, i+1) for i in range(n-1)]
    return [(i, i+1) for i in range(n-2)] + [(n-3 if kind == 'D' else 2, n-1)]


def reflection_check(rng):
    tests = 0
    for kind, sizes in (('A', range(1, 8)), ('D', range(4, 8))):
        for n in sizes:
            for trial in range(4):
                labels = rng.sample(range(n), n)
                e = ma.identity(n)
                for i, j in arrows(n, kind):
                    u, v = rng.sample((labels[i], labels[j]), 2)
                    e[u][v] = -1
                r = [rng.randrange(3 if trial < 2 else 2**100) for _ in range(n)]
                vectors = set(_reflection_candidates(e, r))
                for _ in range(7):
                    g = [rng.randrange(-9, 10) for _ in range(n)]
                    value, vector = optimum(e, r, g)
                    assert vector in vectors and value == min(_dot(g, v) for v in vectors)
                    tests += 1
    print('Classical reflection comparisons', tests, 'OK')
    for n, count in ((6, 833), (7, 4160), (8, 25080)):
        e = ma.identity(n)
        for i, j in arrows(n, 'E'):
            e[i][j] = -1
        r = [3**i for i in range(n)]
        vectors = list(_reflection_candidates(e, r))
        assert len(vectors) == count
        assert all(min(v) >= 0 and _dot(v, _mv(e, v)) == _dot(v, r) for v in vectors)
        if n == 6:
            value, vector = optimum(e, r, [-1]*n)
            assert vector in vectors and value == -max(map(sum, vectors))
        print('E', n, 'interval', count, 'OK')


def mixed_d_check(rng):
    """Directly test every factorization a b = w <= c for D4 and D5."""
    tests = 0
    for n in (4, 5):
        for trial in range(4):
            order = rng.sample(range(n), n)
            c = _canonical_product(order, True)
            e = ma.identity(n)
            for i, j in arrows(n, 'D'):
                if order.index(i) > order.index(j):
                    i, j = j, i
                e[i][j] = -1
            interval = list(signed_interval(c))
            lengths = {w: signed_length(w) for w in interval}
            pairs = []
            for a in interval:
                inverse = [0]*n
                for i, target in enumerate(a, 1):
                    inverse[abs(target)-1] = i if target > 0 else -i
                for w in interval:
                    if lengths[a] > lengths[w]:
                        continue
                    b = tuple(inverse[j-1] if j > 0 else -inverse[-j-1] for j in w)
                    if lengths[a] + signed_length(b) == lengths[w]:
                        pairs.append((tuple(inverse), b, w))
            # Use Euclidean simple roots and Cramer's rule to obtain weights
            # independently of the optimizer's coordinate transformations.
            roots = ma.identity(n)
            for i in range(n-1):
                roots[i][i+1] = -1
            roots[-1][-2] = 1

            def weight(row):
                return [int(ma.frac_det([list(col) if j != i else list(row)
                                         for j, col in enumerate(zip(*roots))]))
                        for i in range(n)]

            def displacement(perm, vec):
                diff = vec.copy()
                for i, target in enumerate(perm):
                    diff[abs(target)-1] -= vec[i] if target > 0 else -vec[i]
                return tuple(diff)

            for reps in range(4):
                # Acyclic placement with mark between two nonempty parts.
                cut = rng.randrange(1, n)
                bound = 3 if reps < 3 else 2**100
                incoming = [rng.randint(1, bound) if order.index(i) >= cut else 0 for i in range(n)]
                outgoing = [rng.randint(1, bound) if order.index(i) < cut else 0 for i in range(n)]
                lam, mu = weight(incoming), weight(outgoing)
                choices = set()
                for ia, b, w in pairs:
                    if _dot(lam, displacement(w, mu)) == 0:
                        choices.add(tuple(x+y for x, y in zip(displacement(ia, lam), displacement(b, mu))))
                for _ in range(8):
                    g = [rng.randrange(-13, 15) for i in range(n)]
                    v = weight(g)
                    value, vector = optimum_mixed(e, incoming, outgoing, g)
                    assert tuple(2*a for a in _mv(ma.transpose(roots), vector)) in choices
                    assert 4*value == min(_dot(v, option) for option in choices)
                    tests += 1
            print('D', n, 'orientation', trial, 'factorizations', len(pairs), 'OK')
    print('Mixed D comparisons', tests, 'OK')


def branch_check():
    # Stars with one sink w and j unit branches t_i -> w. Only w exits.
    for j, multiplier in enumerate((1, 2, 4), 1):
        e = ma.identity(j + 1)
        for i in range(1, j+1):
            e[i][0] = -1
        for q in (1, 2, 2**140):
            r, g = [q]+[0]*j, [-1]+[0]*j
            assert optimum(e, r, g)[0] == -multiplier*q
    e = [[1, 0, 0], [0, 1, -1], [0, 0, 1]]
    value, x = optimum(e, [2, 1, 2], [-1, -1, -1])
    assert value == -8 and x == (2, 3, 3)
    print('Stars and disconnected blocks OK')


if __name__ == '__main__':
    rng = Random(8612)
    signed_check(rng)
    mixed_d_check(rng)
    reflection_check(rng)
    branch_check()
