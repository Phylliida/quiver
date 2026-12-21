"""The simultaneous transjective test of P11-REGULAR.

Input rows must be the two Euler functionals of the theorem, possibly
restricted to a full subquiver. The returned verdict concerns existence
of an exceptional solution. None leaves only regular solutions open.
"""

from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _dot, _mv, _power
from p11_perp import ma


def _finite_type(euler):
    form = ma.sym(euler)
    return all(ma.frac_det([row[:k] for row in form[:k]]) > 0
               for k in range(1, len(form) + 1))


def _meeting(columns, left, right):
    for index, vector in enumerate(zip(*columns)):
        if _dot(left, vector) < 0 and _dot(right, vector) < 0:
            return index, vector
    return None


def _dynkin(euler, left, right):
    inverse = ma.int_inverse(euler)
    advance = ma.mat_mul(ma.transpose(inverse), euler)
    advance = [[-v for v in row] for row in advance]
    active = dict(enumerate(map(tuple, inverse)))
    level = 0
    while active:
        for index, vector in active.items():
            if _dot(left, vector) < 0 and _dot(right, vector) < 0:
                return dict(kind='Dynkin', level=level, orbit=index, vector=vector)
        successors = {i: _mv(advance, v) for i, v in active.items()}
        active = {i: v for i, v in successors.items() if min(v) >= 0}
        level += 1
    return None


def _first_level(euler, inverse, advance, right):
    """Least b with a right-negative slice member, or None by the two cutoffs."""
    projectives = ma.transpose(inverse)

    def negative(power):
        row = ma.mat_mul([right], power)[0]
        return min(_mv(inverse, row)) < 0

    d = len(euler)
    if negative(ma.identity(d)):
        return 0
    # Columns of inverse are the injectives, so this is the total size of L.
    length = sum(max(0, -_dot(right, v)) for v in projectives)
    if length == 0:
        return None
    limit = d + 4*d*d*(length + 1)
    reverse = ma.mat_mul(inverse, ma.transpose(euler))  # minus the inverse power
    size = 2 + d + length + sum(abs(x) for matrix in (euler, inverse, advance, reverse)
                                 for row in matrix for x in row)
    height = size**2 * factorial(d - 1) * (2*size)**(d - 1)
    cap = d * height**(2*d) * (1 + 4*limit*size)**d
    low, high, power = 0, 1, advance
    while True:
        if any(abs(x) > cap for row in power for x in row):
            return None
        if negative(power):
            break
        if high >= limit:
            return None
        low, high = high, 2*high
        power = ma.mat_mul(power, power)
    while low + 1 < high:
        mid = (low + high) // 2
        if negative(_power(advance, mid)):
            high = mid
        else:
            low = mid
    return high


def _direction(euler, left, right, kind):
    """Return (witness, decisive) in one transjective direction."""
    inverse = ma.int_inverse(euler)
    projectives = ma.transpose(inverse)
    advance = [[-v for v in row] for row in ma.mat_mul(projectives, euler)]
    start = _first_level(euler, inverse, advance, right)
    if start is None:
        return None, False
    columns = ma.mat_mul(_power(advance, start), projectives)
    d = len(euler)
    for level in range(start, start + 4*d*d + d + 1):
        hit = _meeting(columns, left, right)
        if hit is not None:
            index, vector = hit
            return dict(kind=kind, level=level, orbit=index, vector=vector), True
        if all(_dot(left, v) >= 0 for v in zip(*columns)):
            break
        columns = ma.mat_mul(advance, columns)
    return None, True


def simultaneous(euler, left, right):
    """Test all transjectives, returning a dimension vector in input coordinates."""
    n = len(euler)
    if len(left) != n or len(right) != n or any(len(row) != n for row in euler):
        raise ValueError('Expected one coefficient of each row per vertex')
    if any(euler[i][i] != 1 or any(x > 0 and i != j for j, x in enumerate(row))
           for i, row in enumerate(euler)):
        raise ValueError('Expected Euler matrix of an acyclic quiver')
    edges = [(i, j) for i, row in enumerate(euler) for j, x in enumerate(row) if x < 0]
    if ma.linear_extension(n, edges) is None:
        raise ValueError('Expected an acyclic quiver')
    remaining = []
    for part in ma.components(ma.sym(euler)):
        form = [[euler[i][j] for j in part] for i in part]
        f = tuple(left[i] for i in part)
        g = tuple(right[i] for i in part)
        if min(f) >= 0 or min(g) >= 0:
            continue
        if _finite_type(form):
            hit = _dynkin(form, f, g)
        else:
            hit, decisive = _direction(form, f, g, 'preprojective')
            if hit is None:
                hit, dual_decisive = _direction(ma.transpose(form), g, f, 'preinjective')
                if not (decisive or dual_decisive):
                    remaining.append(tuple(part))
        if hit is not None:
            vector = [0]*n
            for label, value in zip(part, hit['vector']):
                vector[label] = value
            hit.update(verdict=True, orbit=part[hit['orbit']], vector=tuple(vector),
                       values=(_dot(left, vector), _dot(right, vector)))
            return hit
    return dict(verdict=None if remaining else False, regular_components=tuple(remaining))
