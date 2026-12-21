"""Check the two slice directions, large indices, finite lists and regular examples."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_slices import simultaneous, ma, _dot, _mv


def kronecker_levels():
    # In the m-arrow quiver let p be the translate of P_0 at level a.
    # -chi(p,-) first becomes negative there. -chi(-,p) stops there.
    # Their intersection singles out the real root p. Transpose for injectives.
    cases = 0
    for m in (2, 3, 5, 17):
        euler = [[1, -m], [0, 1]]
        for level in (0, 1, 2, 7, 32, 130, 2**130 + 317 if m == 2 else 199):
            if m == 2:
                a, b = 2*level + 1, 2*level + 2
            else:
                a, b = 1, m
                for _ in range(2*level):
                    a, b = b, m*b - a
            assert a*a + b*b - m*a*b == 1
            left = (m*b - a, -b)
            right = (-a, m*a - b)
            for form, f, g, kind in ((euler, left, right, 'preprojective'),
                                     (ma.transpose(euler), right, left, 'preinjective')):
                hit = simultaneous(form, f, g)
                assert hit['verdict'] and hit['kind'] == kind and hit['level'] == level, hit
                assert hit['vector'] == (a, b) and hit['values'] == (-1, -1)
                cases += 1
    print('Kronecker levels', cases, 'OK')


def dynkin_lists():
    # Compare with all intervals of every orientation of a four-vertex path.
    vectors = [tuple(int(i <= k <= j) for k in range(4))
               for i in range(4) for j in range(i, 4)]
    rows = [tuple(-int(i == j) for i in range(4)) for j in range(4)]
    rows += [(1, -1, 1, 0), (-1, 1, 1, -1), (0, 1, -1, 1)]
    cases = 0
    for bits in product((0, 1), repeat=3):
        euler = ma.identity(4)
        for i, bit in enumerate(bits):
            euler[i+bit][i+1-bit] = -1
        for f, g in product(rows, repeat=2):
            expected = [v for v in vectors if _dot(f, v) < 0 and _dot(g, v) < 0]
            hit = simultaneous(euler, f, g)
            assert hit['verdict'] == bool(expected)
            if expected:
                assert hit['vector'] in expected
            cases += 1
    print('Dynkin path comparisons', cases, 'OK')


def remaining_cases():
    # Each tuple is an actual contracted example in the paper. The first
    # three have regular witnesses and the last two have no solution at all.
    examples = [
        ([(0, 1, 2), (1, 2, 2), (2, 3, 2), (0, 3, 3)],
         (2, -1, 0, 0), (0, 0, -1, 2), (0, 1, 2, 0)),
        ([(0, 1, 1), (2, 1, 2), (0, 4, 1), (3, 4, 1), (3, 5, 2)],
         (1, -1, 0, 0, 0, 0), (0, 0, 0, -1, 1, 0), (1, 4, 2, 4, 1, 2)),
        ([(0, 1, 1), (2, 1, 2), (3, 0, 1), (3, 4, 2)],
         (1, -1, 0, 0, 0), (1, 0, 0, -1, 0), (1, 4, 2, 4, 2)),
        ([(0, 1, 19)], (3, -1), (-6, 3), None),
        ([(0, 1, 4)], (1, -2), (-2, 1), None),
    ]
    for arrows, f, g, vector in examples:
        euler = ma.identity(len(f))
        for source, target, weight in arrows:
            euler[source][target] = -weight
        hit = simultaneous(euler, f, g)
        assert hit['verdict'] is None
        assert hit['regular_components'] == (tuple(range(len(f))),)
        if vector:
            assert _dot(vector, _mv(euler, vector)) == 1
            assert _dot(f, vector) < 0 and _dot(g, vector) < 0
    euler = [[1, -3], [0, 1]]
    assert simultaneous(euler, (1, -1), (-1, 1))['verdict'] is None
    # Two disjoint feasible halfspaces with a finite first G-negative index.
    assert simultaneous(euler, (3, -1), (-1, 0))['verdict'] is False
    print('Regular and exclusion cases', len(examples) + 2, 'OK')


if __name__ == '__main__':
    kronecker_levels()
    dynkin_lists()
    remaining_cases()
