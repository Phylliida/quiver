"""Tests for a stall forcing p_X <= p_Y with X held fixed (P11-REGULAR).

A true verdict certifies that a witness exists, a false verdict certifies
that it cannot exist, and None denotes the unresolved regular case. Inputs
use zero-based labels of a connected wild mutation-acyclic quiver.
"""

from collections import deque
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_perp import ma, perpendicular
from p11_transjective import _data


def _dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def _mv(matrix, vector):
    return tuple(_dot(row, vector) for row in matrix)


def _power(matrix, exponent):
    result = ma.identity(len(matrix))
    while exponent:
        if exponent & 1:
            result = ma.mat_mul(result, matrix)
        exponent //= 2
        if exponent:
            matrix = ma.mat_mul(matrix, matrix)
    return result


def _result(verdict, reason, **data):
    return dict(verdict=verdict, reason=reason, **data)


def _negative_level(translate, y):
    """Find the first sign change of a known transjective in its finite direction."""
    square = translate
    high = 1
    while min(_mv(square, y)) >= 0:
        square = ma.mat_mul(square, square)
        high *= 2
    low = high // 2
    while low + 1 < high:
        mid = (high + low) // 2
        if min(_mv(_power(translate, mid), y)) < 0:
            high = mid
        else:
            low = mid
    return low


def _mesh(euler, levels, start, f, reason, **data):
    # Data in levels is indexed by the direction of the mesh arrows.
    d = len(euler)
    todo = deque([start])
    seen = {start}
    while todo:
        level, i = todo.popleft()
        value = _dot(f, levels[level][i])
        if value < 0:
            return _result(True, reason, orbit=i, advances=level - start[0], value=value, **data)
        for j in range(d):
            if euler[j][i] < 0:
                target = (level, j)
            elif euler[i][j] < 0:
                target = (level + 1, j)
            else:
                continue
            t, v = target
            if t < len(levels) and v in levels[t] and target not in seen:
                seen.add(target)
                todo.append(target)
    return _result(False, reason, **data)


def _finite(euler, y, f):
    projectives = ma.inv_unitri(euler)
    advance = ma.coxeter_inverse(euler)
    active = dict(enumerate(map(tuple, projectives)))
    levels = []
    start = None
    while active:
        for i, v in active.items():
            if v == y:
                start = (len(levels), i)
        levels.append(active)
        successors = {i: _mv(advance, v) for i, v in active.items()}
        active = {i: v for i, v in successors.items() if min(v) >= 0}
    if start is None:
        raise ValueError('Expected a Dynkin root')
    return _mesh(euler, levels, start, f, 'Dynkin')


def _slice(euler, y, f, preprojective):
    if preprojective:
        back = ma.coxeter(euler)
        initial = ma.inv_unitri(euler)
        reason = 'preprojective'
    else:
        back = ma.coxeter_inverse(euler)
        initial = ma.transpose(ma.inv_unitri(euler))
        reason = 'preinjective'
    level = _negative_level(back, y)
    at_zero = _mv(_power(back, level), y)
    index = initial.index(list(at_zero))
    size = len(euler) if preprojective else min(level, len(euler))
    advance = ma.coxeter_inverse(euler)
    offset = _power(ma.int_inverse(back), level)
    active = {i: _mv(offset, v) for i, v in enumerate(initial)}
    assert active[index] == y
    levels = [active]
    for _ in range(size):
        active = {i: _mv(advance, v) for i, v in active.items()}
        levels.append(active)
    return _mesh(euler, levels, (0, index), f, reason, level=level)


def _roots_below_delta(euler, index, delta):
    # Delete a vertex of mark one, then enumerate the Dynkin roots by reflection.
    d = len(euler)
    cartan = ma.sym(euler)
    seen = {tuple(row) for i, row in enumerate(ma.identity(d)) if i != index}
    queue = deque(seen)
    while queue:
        root = queue.popleft()
        yield root
        yield tuple(a - b for a, b in zip(delta, root))
        for i in range(d):
            if i == index:
                continue
            v = list(root)
            v[i] -= _dot(cartan[i], root)
            if v[i] >= 0 and tuple(v) not in seen:
                seen.add(tuple(v))
                queue.append(tuple(v))


def _tube(euler, y, f):
    d = len(y)
    psi = ma.coxeter(euler)
    # Every coordinate deleted from a connected affine diagram gives a
    # nonsingular minor. A nonzero adjugate column spans the radical.
    _, adj = ma.fl_adjugate(ma.sym(euler))
    column = [abs(row[0]) for row in adj[-1]]
    delta = tuple(x // min(column) for x in column)
    if _dot(f, delta) < 0:
        return _result(True, 'affine preinjective growth')
    v, total = y, [0] * d
    for period in range(1, d + 1):
        total = [a + b for a, b in zip(total, v)]
        v = _mv(psi, v)
        if v == y:
            break
    assert v == y and period >= 2
    if period == 2:
        return _result(False, 'rank two tube')
    index = delta.index(1)
    length = total[index]
    for w in _roots_below_delta(euler, index, delta):
        if min(w) < 0 or _dot(delta, _mv(euler, w)):
            continue
        orbit = [w]
        for _ in range(period - 1):
            orbit.append(_mv(psi, orbit[-1]))
        if _mv(psi, orbit[-1]) != w or len(set(orbit)) != period:
            continue
        if tuple(map(sum, zip(*orbit))) != delta:
            continue
        if tuple(map(sum, zip(*orbit[:length]))) == y:
            minimum = min(_dot(f, z) for z in orbit)
            return _result(minimum < 0, 'tube mouth', period=period, minimum=minimum)
    raise ArithmeticError('No matching regular tube')


def _perron_pairing(spectral, eigenvector, vector):
    # Orient the nonzero adjugate column to be strictly positive.
    sign = spectral.R.sign(eigenvector[0])
    value = ma.lin(_mv(spectral.U, vector), eigenvector)
    return sign * spectral.R.sign(value)


def _wild_regular(spectral, y, f):
    # f applied to the Perron projection of y for the inverse Coxeter map.
    polynomial, adj = ma.fl_adjugate(spectral.ci)
    numerator = [_dot(f, _mv(a, y)) for a in reversed(adj)]
    sign = spectral.R.sign(numerator) * spectral.R.sign(ma.pderiv(polynomial))
    if sign >= 0:
        return _result(False, 'regular spectral exclusion', sign=sign)
    square = _mv(spectral.c, _mv(spectral.c, y))
    pairing = _dot(y, _mv(spectral.U, square))
    if pairing <= 0:
        return _result(True, 'regular translation', pairing=pairing)
    return _result(None, 'regular reachability', pairing=pairing)


def reduced_test(euler, y, f):
    """Run the tests in the component containing the starting module Y."""
    part = next(p for p in ma.components(ma.sym(euler)) if any(y[i] for i in p))
    euler = [[euler[i][j] for j in part] for i in part]
    y = tuple(y[i] for i in part)
    f = tuple(f[i] for i in part)
    if min(y) < 0 or _dot(y, _mv(euler, y)) != 1:
        raise ValueError('Expected a positive exceptional class')
    if _dot(f, y) < 0:
        return _result(True, 'negative start')
    d = len(y)
    quiver = [[euler[j][i] - euler[i][j] for j in range(d)] for i in range(d)]
    spectral = ma.ExactOrder(quiver, range(d), dominance=False)
    if spectral.type == 'wild':
        a = _perron_pairing(spectral, spectral.ym, y)
        b = _perron_pairing(spectral, spectral.yp, y)
        if a == b:
            return _slice(euler, y, f, a < 0)
        return _wild_regular(spectral, y, f)
    if ma.frac_det(ma.sym(euler)):
        return _finite(euler, y, f)
    q = lcm(*range(1, 2 * d * d + 1))
    translated = _mv(_power(spectral.c, q), y)
    if translated == y:
        return _tube(euler, y, f)
    return _slice(euler, y, f, sum(translated) < sum(y))


def fixed_witness(B, x, y):
    """Is there a word avoiding X forcing p_X <= p_Y by legality alone?"""
    B = tuple(tuple(map(int, row)) for row in B)
    _, regular, order, _, _ = _data(B)
    if x == y or x not in regular or y not in regular:
        raise ValueError('Expected two distinct regular labels')
    hom = ma.inv_unitri(ma.companion(B, order))
    if hom[order.index(x)][order.index(y)]:
        return _result(True, 'direct Hom')
    data = perpendicular(B, x)
    return reduced_test(data['euler'], data['projected'][y], data['f'])
