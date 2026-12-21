"""Check every stored subset and distinguishing suffix in the prefix bound."""

from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tlp_orders as tlp


def instance(k):
    left = [tuple(range(i, i + 4)) for i in range(0, 4 * k, 4)]
    right = [tuple(range(i, i + 4)) for i in range(4 * k, 8 * k, 4)]
    high, low = 8 * k, 8 * k + 1
    matrix = [[0] * (8 * k + 2) for _ in range(8 * k + 2)]
    arrows = [(u, v) for chain in left + right for u, v in zip(chain, chain[1:])]
    arrows.extend((chain[0], high) for chain in left)
    arrows.extend((low, chain[3]) for chain in right)
    arrows.extend((x[3], y[0]) for x, y in product(left, right))
    for u, v in arrows:
        matrix[u][v] = 1
        matrix[v][u] = -1
    order = (high, *range(8 * k), low)
    return (tlp.tup(matrix), tlp.orient(matrix, order)), left, right


def extensions(edges, unused, order=()):
    if not unused:
        yield order
    for u in unused:
        if all((v, u) not in edges for v in unused):
            yield from extensions(edges, unused - {u}, order + (u,))


def representatives(matrix, edges, k):
    vertices = frozenset(range(len(matrix)))
    if len(matrix) == 10:
        # All linear extensions, i.e. the entire wiggle class.
        yield from extensions(edges, vertices)
        return
    # At rank 18 enumerate the legal signs by precedence constraints.
    # For each sign the successor class is independent of its representative.
    incoming = {u for u in vertices if matrix[u][k] > 0}
    outgoing = {u for u in vertices if matrix[k][u] > 0}
    earlier = {u for u in vertices if (u, k) in edges}
    later = {u for u in vertices if (k, u) in edges}
    for side, test in ((later, tlp.plus_ok), (earlier, tlp.minus_ok)):
        constraints = edges.union(product(outgoing & side, incoming & side))
        order = next(extensions(constraints, vertices), None)
        if order is not None and test(matrix, order, k) is not None:
            yield order


@lru_cache(None)
def moves(matrix, edges, k):
    # Keep tlp_orders.moves and its definitions of both signs. Supply the
    # representatives directly to avoid scanning 18! permutations per move.
    def reps(matrix, edges):
        return representatives(matrix, edges, k)
    with patch.object(tlp, 'reps', reps):
        return frozenset(tlp.moves(matrix, edges, k))


def run(states, word):
    for k in word:
        states = {target for state in states for target in moves(*state, k)}
    return states


def lp(state):
    return all(moves(*state, k) for k in range(len(state[0])))


def verify(k):
    start, left, right = instance(k)
    pairs = list(product(range(k), repeat=2))
    setup = [chain[2] for chain in left] + [chain[1] for chain in right]
    initial = run({start}, setup)
    assert len(initial) == 2 ** (2 * k) and all(map(lp, initial))
    common = next(iter(initial))[0]
    signatures = set()
    for mask in range(1 << len(pairs)):
        prefix = list(setup)
        for bit, (i, j) in enumerate(pairs):
            d, e = left[i][3], right[j][0]
            prefix.extend((d, e, e, d) if mask >> bit & 1 else (d,) * 4)
        states = run({start}, prefix)
        assert states and states <= initial
        assert {matrix for matrix, _ in states} == {common}
        signature = 0
        for bit, (i, j) in enumerate(pairs):
            a, b = left[i][:2]
            g, h = right[j][2:]
            final = run(states, (a, b, b, a, g, h, h, g))
            if not any(map(lp, final)):
                signature |= 1 << bit
        assert signature == mask
        signatures.add(signature)
    print(f'k={k} n={len(common)} prefixes={len(signatures)} length={len(prefix)} '
          f'matrices=1 queries={len(signatures) * len(pairs)} OK')


if __name__ == '__main__':
    for size in (1, 2):
        verify(size)
