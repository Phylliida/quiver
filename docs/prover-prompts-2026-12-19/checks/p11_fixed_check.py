"""Regression checks for the two slice directions, large levels and regular tests."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _mv, _power, fixed_witness, reduced_test
from p11_perp import ma
from p11_perp_check import root
from tlp_orders import mut


def check_levels():
    checked = 0
    for arrows in (2, 3):
        euler = [[1, -arrows], [0, 1]]
        levels = (0, 1, 7, 2 ** 64) if arrows == 2 else (0, 1, 7, 85)
        for a in levels:
            # The first orbit of the generalized Kronecker quiver.
            if arrows == 2:
                p = (2 * a + 1, 2 * a + 2)
                i = (2 * a + 1, 2 * a)
            else:
                p = _mv(_power(ma.coxeter_inverse(euler), a), (1, 3))
                i = _mv(_power(ma.coxeter(euler), a), (1, 0))
            for y, kind in ((p, 'preprojective'), (i, 'preinjective')):
                report = reduced_test(euler, y, [0, 0])
                assert report['reason'] == kind and report['level'] == a
                assert report['verdict'] is False
                checked += 1
    print('Kronecker levels', checked, 'OK')


def check_tubes():
    checked = 0
    for n in range(3, 10):
        euler = ma.identity(n)
        euler[0][-1] = -1
        for i in range(n - 1):
            euler[i][i + 1] = -1
        for length in range(1, n - 1):
            y = [0] + [1] * length + [0] * (n - length - 1)
            # f(v)=v_0-v_last vanishes on the whole regular category.
            report = reduced_test(euler, y, [1] + [0] * (n - 2) + [-1])
            assert report['verdict'] is False
            # f(v)=-v_last detects sufficiently late preinjectives.
            report = reduced_test(euler, y, [0] * (n - 1) + [-1])
            assert report['verdict'] is True
            checked += 2
    print('tube checks', checked, 'OK')


def check_pairs():
    five = root(5, [(0, 3, 2), (0, 4, 3), (1, 2, 1), (1, 4, 1), (2, 4, 1), (3, 1, 1)])
    report = fixed_witness(mut(mut(five, 2), 1), 2, 1)
    assert report['verdict'] is True and report['pairing'] == 0
    lookahead = root(5, [(0, 1, 3), (1, 3, 1), (2, 3, 8), (3, 4, 22), (4, 2, 3)])
    report = fixed_witness(lookahead, 2, 4)
    assert report['verdict'] is False and report['reason'] == 'preinjective'
    layered = root(4, [(0, 1, 1), (0, 2, 1), (1, 3, 1), (2, 3, 1), (0, 3, 1)])
    report = fixed_witness(mut(mut(layered, 1), 2), 1, 2)
    assert report['verdict'] is None and report['pairing'] == 2
    print('fixed regular pairs 3 OK')


if __name__ == '__main__':
    check_levels()
    check_tubes()
    check_pairs()
