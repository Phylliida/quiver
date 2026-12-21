"""Conditioned sample for the translation case of fixed_witness.

Select connected unit-weight wild roots. For each root, try interior pairs
in random order, mutating x then y. Keep at most one qualifying pair per
root draw. The selection never uses a stall search or witness length.
"""

from collections import Counter
from itertools import permutations
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tlp_orders as tlp
from p10_check import rand_acyclic
from p11_fixed import fixed_witness
from p11_fixed_compare import cached_orders, height_classes, shortest_stall
from p11_transjective import _data, ma


def selected(seed, count, n):
    rng = Random(seed)
    seen = set()
    for draw in range(1, 5001):
        root = rand_acyclic(rng, n, p=0.5, wmax=1)
        arrows = [(i, j) for i, row in enumerate(root) for j, b in enumerate(row) if b > 0]
        order = ma.linear_extension(n, arrows)
        if ma.ExactOrder(root, order, dominance=False).type != 'wild':
            continue
        interior = [i for i, row in enumerate(root) if min(row) < 0 < max(row)]
        pairs = [(x, y) for x, y in permutations(interior, 2) if root[x][y] <= 0]
        rng.shuffle(pairs)
        for x, y in pairs:
            matrix = tlp.tup(tlp.mut(tlp.mut(root, x), y))
            if not {x, y} <= _data(matrix)[1]:
                continue
            report = fixed_witness(matrix, x, y)
            if report['verdict'] is not True or report['reason'] == 'direct Hom':
                continue
            # Change the rest of the cluster, retaining the two variables.
            others = [k for k in range(n) if k != x and k != y]
            for _ in range(rng.randrange(4)):
                k = rng.choice(others)
                matrix = tlp.tup(tlp.mut([list(row) for row in matrix], k))
            classes = height_classes(matrix, _data(matrix)[3])
            starts = [orientation for orientation, p in classes if p[x] > p[y]]
            if not starts or (matrix, x, y) in seen:
                continue
            seen.add((matrix, x, y))
            yield draw, matrix, x, y, starts
            break
        if len(seen) == count:
            return
    raise AssertionError('Requested sample size exceeded the draw budget')


def verify(seed, count, rank, depth):
    # Finish selecting all inputs before looking for any witness.
    sample = list(selected(seed, count, rank))
    lengths = Counter()
    print('seed', seed, 'rank', rank, 'sample size', len(sample), flush=True)
    for draw, matrix, x, y, starts in sample:
        report = fixed_witness(matrix, x, y)
        assert report['verdict'] is True and report['reason'] == 'regular translation'
        word = shortest_stall(matrix, starts, x, depth)
        assert word and x not in word, (draw, matrix, x, y, report, word)
        lengths[len(word)] += 1
        print('draw', draw, 'pair', (x, y), 'starts', len(starts), 'shortest', word, flush=True)
    print('lengths', dict(sorted(lengths.items())), 'OK', flush=True)


if __name__ == '__main__':
    with patch.object(tlp, 'reps', cached_orders):
        verify(451, 15, 5, 7)
        verify(452, 12, 6, 7)
