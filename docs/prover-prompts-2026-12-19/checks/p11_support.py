"""Search for fixed-X comparisons using at most two perpendicular simples.

The support is measured in the simple basis of H = left-perp X intersect
right-perp W. W ranges over initial regular labels reachable from Y by
compatible maps in left-perp X. A certificate proves the fixed-X comparison.
An empty search result leaves the unrestricted fixed-X question open.
"""

from collections import deque
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _dot, _mv
from p11_perp import _gram, _integer_sweep, perpendicular
from p11_transjective import _data, ma


def two_sided(data, w):
    """Return the Euler matrix, the two rows and the embedding into left-perp X."""
    euler = data['euler']
    target = data['projected'][w]
    if _dot(data['f'], target) or data['classes'][w] != list(_mv(data['simples'], target)):
        raise ValueError('Expected W orthogonal to X in both directions')
    # Move W to the last slot of the signed exceptional sequence. Each
    # column changes by minus its left pairing with W times the W column.
    signed = []
    for label, column in data['projected'].items():
        if label != w:
            coefficient = _dot(target, _mv(euler, column))
            signed.append([a - coefficient * b for a, b in zip(column, target)])
    initial = ma.transpose(signed)
    form = _gram(euler, initial)
    new_basis = _integer_sweep(form, [sum(column) for column in signed])
    embedding = ma.mat_mul(initial, new_basis)
    assert min(map(min, embedding)) >= 0
    assert all(_dot(target, _mv(euler, column)) == 0 for column in ma.transpose(embedding))
    left = tuple(ma.mat_mul([data['f']], embedding)[0])
    right = _mv(ma.transpose(embedding), _mv(euler, target))
    return _gram(euler, embedding), left, right, embedding


def _kronecker(m, rows):
    """Find (u_r,u_{r+1}) for r>=1 with both row values strictly negative."""
    def passes(x, y):
        return all(a * x + b * y < 0 for a, b in rows)

    if m == 1:
        return (1, 1) if passes(1, 1) else None
    if m == 2:
        # u_r = r. Start at the first r satisfying every decreasing row.
        r = 1
        for a, b in rows:
            if a + b < 0:
                r = max(r, b // (-a - b) + 1)
        return (r, r + 1) if passes(r, r + 1) else None
    if m < 1:
        return None
    # Beyond this bound u_{r+1}/u_r is closer to the large quadratic
    # root than any sign-changing threshold from the two integer rows.
    bound = max(abs(z) for row in rows for z in row).bit_length() + 2
    x, y = 1, m
    for _ in range(bound):
        if passes(x, y):
            return x, y
        x, y = y, m * y - x
    return None


def small_root(euler, left, right):
    """Decide the two strict inequalities on exceptional supports of size <=2."""
    n = len(euler)
    for i in range(n):
        if left[i] < 0 and right[i] < 0:
            return tuple(int(j == i) for j in range(n))
    for i, j in permutations(range(n), 2):
        m = -euler[i][j] - euler[j][i]
        values = _kronecker(m, ((left[i], left[j]), (right[i], right[j])))
        if values is not None:
            root = [0] * n
            root[i], root[j] = values
            return tuple(root)
    return None


def _prefixes(labels, hom, x, y):
    """Follow Hom maps between initial regular variables, starting at Y."""
    queue = deque([(y,)])
    seen = {y}
    while queue:
        prefix = queue.popleft()
        u = prefix[-1]
        if hom[x][u]:
            yield prefix, True
            continue
        if not hom[u][x]:
            yield prefix, False
        for v in labels:
            if v not in seen and v != x and hom[v][u]:
                seen.add(v)
                queue.append(prefix + (v,))


def support_witness(matrix, x, y):
    """Find an initial Hom path to X or one completed by a small-support test."""
    matrix = tuple(tuple(map(int, row)) for row in matrix)
    _, regular, order, _, _ = _data(matrix)
    if x == y or not {x, y} <= regular:
        raise ValueError('Expected distinct regular labels')
    inverse = ma.inv_unitri(ma.companion(matrix, order))
    hom = {i: {j: inverse[order.index(i)][order.index(j)] for j in regular} for i in regular}
    prefixes = list(_prefixes(sorted(regular), hom, x, y))
    for path, direct in prefixes:
        if direct:
            return dict(path=path + (x,), reason='initial Hom path')
    if not prefixes:
        return None
    data = perpendicular(matrix, x)
    for path, _ in prefixes:
        w = path[-1]
        euler, left, right, embedding = two_sided(data, w)
        k = small_root(euler, left, right)
        if k is not None:
            a, b = -_dot(right, k), -_dot(left, k)
            assert a > 0 and b > 0 and _dot(k, _mv(euler, k)) == 1
            z = tuple(u + a * v for u, v in zip(_mv(embedding, k), data['projected'][w]))
            assert _dot(data['f'], z) == -b
            return dict(path=path, reason='two-sided perpendicular', K=k, Z=z, a=a, b=b)
    return None
