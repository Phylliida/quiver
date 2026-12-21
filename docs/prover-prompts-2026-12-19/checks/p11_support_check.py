"""Compare the two-simple support test with all 100 open pairs of seeds 131,132."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tlp_orders as tlp
from p11_fixed import _dot, _mv, fixed_witness
from p11_fixed_compare import cached_orders, height_classes, random_inputs, shortest_stall
from p11_perp import perpendicular
from p11_perp_check import root
from p11_support import _kronecker, small_root, support_witness, two_sided
from p11_transjective import _data


def compare(seed, rank, depth):
    counts = Counter()
    for number, matrix, pairs in random_inputs(seed, 50, rank):
        classes = list(height_classes(matrix, _data(matrix)[3]))
        for x, y in pairs:
            if fixed_witness(matrix, x, y)['verdict'] is not None:
                continue
            answer = support_witness(matrix, x, y)
            starts = [a for a, height in classes if height[x] > height[y]]
            word = shortest_stall(matrix, starts, x, depth)
            assert (answer is not None) == (word is not None), (number, x, y, answer, word)
            if answer is not None:
                print('input', number, 'pair', (x, y), 'word', word, answer)
            counts[answer is not None] += 1
    print('seed', seed, 'rank', rank, 'depth', depth, 'certified', counts[True],
          'without certificate', counts[False])
    return counts


def check_three_vertices():
    q = root(5, [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 3, 1), (1, 4, 1), (2, 3, 1)])
    matrix = tlp.tup(tlp.mut(tlp.mut(q, 1), 2))
    euler, left, right, _ = two_sided(perpendicular(matrix, 1), 2)
    assert euler == [[1, -1, -3], [0, 1, 0], [0, 0, 1]]
    assert left == (1, -1, -1) and right == (-1, 0, 1)
    assert small_root(euler, left, right) is None
    assert support_witness(matrix, 1, 2) is None
    k = (3, 3, 1)
    assert _dot(k, _mv(euler, k)) == 1
    assert (_dot(left, k), _dot(right, k)) == (-1, -2)
    starts = [a for a, p in height_classes(matrix, _data(matrix)[3]) if p[1] > p[2]]
    word = shortest_stall(matrix, starts, 1, 3)
    assert len(starts) == 2 and word == (4, 0, 3)
    print('three-vertex counterexample', k, 'starts', len(starts), 'shortest', word)


def check_kronecker():
    # Large index on the double arrow. The admissible lower end is strict.
    t = 2 ** 100
    assert _kronecker(2, ((-t-1, t), (t+3, -t-2))) == (t+1, t+2)
    assert _kronecker(2, ((-t-1, t), (t+2, -t-1))) is None
    # Direct enumeration of the norm-one vectors for small weights and rows.
    samples = 0
    for m in (1, 2, 3, 4):
        roots = [(x, y) for x in range(1, 160) for y in range(x, 160)
                 if x*x + y*y - m*x*y == 1]
        for values in product(range(-4, 5), repeat=4):
            rows = (values[:2], values[2:])
            first = next((v for v in roots if all(_dot(row, v) < 0 for row in rows)), None)
            assert _kronecker(m, rows) == first, (m, rows, first)
            samples += 1
    print('Kronecker tests', samples, 'plus two large-index cases')


if __name__ == '__main__':
    check_kronecker()
    with patch.object(tlp, 'reps', cached_orders):
        rank_four = compare(131, 4, 6)
        rank_five = compare(132, 5, 5)
        assert rank_four == {False: 39}
        assert rank_five == {False: 52, True: 9}
        check_three_vertices()
    print('OK')
