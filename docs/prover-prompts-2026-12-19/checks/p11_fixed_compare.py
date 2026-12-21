"""Compare fixed_witness with a breadth-first search of all proper lifts.

Run with no arguments for the published samples, or with seed, number of
qualifying inputs, rank and depth.  The random sample uses all ordered pairs
of regular labels. The family sample exercises nonempty positive starts.
"""

from collections import Counter, deque
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tlp_orders as tlp
from p10_check import rand_acyclic
from p11_fixed import fixed_witness
from p11_perp_check import root
from p11_transjective import _data, ma


# A wiggle representative depends on the support and orientation only.
# Cache complete lists from the original permutation enumerator. The moves
# themselves use the actual integer matrix, including arrow multiplicities.
_all_orders = lru_cache(maxsize=4096)(tlp.reps)


@lru_cache(maxsize=4096)
def _support(matrix):
    return tuple(tuple(int(v != 0) for v in row) for row in matrix)


def cached_orders(matrix, orientation):
    return _all_orders(_support(matrix), orientation)


def height_classes(matrix, reference):
    """Enumerate the whole winding class and integrate the height differences."""
    orientations = {tlp.orient(matrix, order) for order in permutations(range(len(matrix)))}
    for orientation in orientations:
        height = {0: 0}
        todo = [0]
        while todo:
            i = todo.pop()
            for j, weight in enumerate(matrix[i]):
                if weight and j not in height:
                    # Difference of the two indicators of i preceding j.
                    height[j] = height[i] + ((i, j) in reference) - ((i, j) in orientation)
                    todo.append(j)
        assert len(height) == len(matrix)
        if all(height[j] - height[i] == 1 - int((i, j) in orientation)
               for i, j in reference):
            yield orientation, height


def shortest_stall(matrix, starts, x, depth):
    """Return a shortest word avoiding x that leaves no lift, or None."""
    if not starts:
        return ()
    letters = [i for i in range(len(matrix)) if i != x]
    initial = frozenset((matrix, a) for a in starts)
    queue = deque([(initial, ())])
    seen = {initial}
    while queue:
        states, word = queue.popleft()
        if len(word) == depth:
            continue
        for k in letters:
            successors = frozenset(next_state for b, a in states
                                   for next_state in tlp.moves(b, a, k))
            if not successors:
                return word + (k,)
            # Identical sets of labelled states have identical continuations.
            if len(word) + 1 < depth and successors not in seen:
                seen.add(successors)
                queue.append((successors, word + (k,)))
    return None


def random_inputs(seed, count, rank):
    rng = Random(seed)
    accepted = 0
    while accepted < count:
        initial = rand_acyclic(rng, rank, wmax=rng.choice((1, 2, 3)))
        matrix = initial
        for _ in range(rng.randint(1, 8)):
            matrix = tlp.mut(matrix, rng.randrange(rank))
        arrows = [(i, j) for i, row in enumerate(initial) for j, b in enumerate(row) if b > 0]
        order = ma.linear_extension(rank, arrows)
        if ma.ExactOrder(initial, order, dominance=False).type != 'wild':
            continue
        matrix = tlp.tup(matrix)
        regular = _data(matrix)[1]
        if len(regular) >= 2:
            accepted += 1
            yield accepted, matrix, permutations(sorted(regular), 2)


def family_inputs():
    # Vary the two outer weights of the five-vertex example independently.
    for a, b in product(range(1, 5), repeat=2):
        initial = root(5, [(0, 3, a), (0, 4, b), (1, 2, 1), (1, 4, 1),
                           (2, 4, 1), (3, 1, 1)])
        matrix = tlp.tup(tlp.mut(tlp.mut(initial, 2), 1))
        yield (a, b), matrix, [(2, 1)]


def compare(inputs, depth):
    counts = Counter()
    reasons = Counter()
    lengths = Counter()
    tested = starts_total = 0
    for tag, matrix, pairs in inputs:
        tested += 1
        reference = _data(matrix)[3]
        classes = list(height_classes(matrix, reference))
        for x, y in pairs:
            starts = [a for a, p in classes if p[x] > p[y]]
            starts_total += len(starts)
            word = shortest_stall(matrix, starts, x, depth)
            report = fixed_witness(matrix, x, y)
            verdict = report['verdict']
            reasons[report['reason']] += 1
            if not starts:
                status = 'empty'
            elif word is not None:
                status = 'stall'
                lengths[str(verdict), len(word)] += 1
            else:
                status = 'survives'
            counts[str(verdict), status] += 1
            if word or (verdict is True and word is None):
                print('input', tag, 'pair', (x, y), 'starts', len(starts),
                      'verdict', verdict, 'shortest through', depth, word, flush=True)
            if verdict is False and word is not None:
                raise AssertionError((tag, matrix, x, y, report, word))
    print('inputs', tested, 'depth', depth, 'ordered pairs', sum(counts.values()),
          'initial classes counted per pair', starts_total)
    print('counts', dict(sorted(counts.items())))
    print('reasons', dict(sorted(reasons.items())))
    print('nonempty witness lengths', dict(sorted(lengths.items())), flush=True)
    return counts


def main(args):
    if args:
        runs = [tuple(map(int, args))]
    else:
        runs = [(131, 50, 4, 6), (132, 50, 5, 5)]
    with patch.object(tlp, 'reps', cached_orders):
        for seed, count, rank, depth in runs:
            print('random seed', seed, 'rank', rank, flush=True)
            compare(random_inputs(seed, count, rank), depth)
        if not args:
            print('five-vertex family')
            counts = compare(family_inputs(), 5)
            assert counts == {('True', 'stall'): 16}


if __name__ == '__main__':
    main(sys.argv[1:])
