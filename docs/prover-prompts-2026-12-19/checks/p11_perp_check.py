"""Compare the recovered perpendiculars with two independent contractions."""

from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_perp import ma, perpendicular
from tlp_orders import mut


def root(n, arrows):
    q = [[0] * n for _ in range(n)]
    for u, v, b in arrows:
        q[u][v], q[v][u] = b, -b
    return q


def euler(q):
    return [[int(i == j) - max(b, 0) for j, b in enumerate(row)]
            for i, row in enumerate(q)]


def contraction(q, x):
    keep = [u for u in range(len(q)) if u != x]
    # k_x equals the dimension of the direct sum of the incoming spaces.
    columns = [[int(i == j) if i != x else max(q[j][x], 0) for j in keep]
               for i in range(len(q))]
    arrows = [[max(q[i][j], 0) + max(q[i][x], 0) * max(q[x][j], 0) for j in keep]
              for i in keep]
    f = [max(q[j][x], 0) - max(q[x][j], 0) for j in keep]
    return columns, euler(arrows), f


def check(q, x, y, word, reverse=()):
    b = q
    for k in word:
        b = mut(b, k)
    result = perpendicular(b, x)
    n = len(q)
    # Reconcile the two choices of ambient hereditary section.
    for k in reverse:
        assert max(q[k]) == 0 or min(q[k]) == 0
        q = mut(q, k)
    eye = ma.identity(n)
    label = next(p for p in permutations(range(n))
                 if [[result['ambient'][i][j] for j in p] for i in p] == euler(q)
                 and [result['classes'][x][i] for i in p] == eye[x])
    dims, expected, f = contraction(q, x)
    columns = [result['simples'][i] for i in label]
    perm = next(p for p in permutations(range(n - 1))
                if [[row[j] for j in p] for row in columns] == dims)
    assert [[result['euler'][i][j] for j in perm] for i in perm] == expected
    assert [result['f'][i] for i in perm] == f
    reduced_y = [result['projected'][y][i] for i in perm]
    assert reduced_y == ma.identity(n - 1)[y - int(y > x)]
    assert [result['classes'][y][i] for i in label] == [row[y - int(y > x)] for row in dims]
    print('ambient rank', n, 'reversed', reverse, 'perpendicular rank', n - 1, 'f', f, 'OK')


def random_checks():
    from random import Random
    from p10_check import rand_acyclic
    from p11_transjective import _data
    from tlp_orders import tup

    rng = Random(1526)
    count = 0
    for n in range(4, 10):
        for _ in range(24):
            b = rand_acyclic(rng, n, wmax=3)
            for _ in range(6):
                b = mut(b, rng.randrange(n))
            spectral = ma.ExactOrder(b, ma.winding_order(b), dominance=False)
            if spectral.type != 'wild':
                continue
            _, regular, order, _, _ = _data(tup(b))
            hom = ma.inv_unitri(ma.companion(b, order))
            for x in regular:
                result = perpendicular(b, x)
                assert ma.frac_det(result['euler']) == 1
                vectors = result['projected']
                labels = list(vectors)
                for y in regular - {x}:
                    assert min(vectors[y]) >= 0 or max(vectors[y]) <= 0
                u = [order.index(i) for i in labels]
                k = order.index(x)
                expected = [[hom[j][i] - hom[k][i] * hom[j][k] for j in u] for i in u]
                projected = list(vectors.values())
                pairings = ma.mat_mul(result['euler'], ma.transpose(projected))
                assert ma.mat_mul(projected, pairings) == expected
                count += 1
    print('seed 1526, ranks 4 through 9, perpendiculars', count, 'OK')


if __name__ == '__main__':
    layered = root(4, [(0, 1, 1), (0, 2, 1), (1, 3, 1), (2, 3, 1), (0, 3, 1)])
    check(layered, 1, 2, (1, 2))
    five = root(5, [(0, 3, 2), (0, 4, 3), (1, 2, 1), (1, 4, 1), (2, 4, 1), (3, 1, 1)])
    check(five, 2, 1, (2, 1), (0,))
    random_checks()
