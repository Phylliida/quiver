"""Eight-vertex lookahead and seed certificates for the connected equality test."""

from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p10_seedmove_check import mutX
from p10_seedorders_all import euler, is_acyclic
from tlp_orders import minus_ok, mut, orient, plus_ok, tup


LEFT = (0, 1, 2, 6)
MIDDLE = (3, 4, 7)
RIGHT = (5,)
TOPO = LEFT + MIDDLE + RIGHT
N = len(TOPO)
WORD = (5, 0, 5, 4, 5, 0, 1, 4, 1, 2, 4, 2, 0, 5, 0, 4, 5, 0, 6, 1)


def example():
    root = [[0] * N for _ in range(N)]
    for u, v in [(0, 2), (1, 2), (2, 6), *product(LEFT, MIDDLE), *product(MIDDLE, RIGHT)]:
        root[u][v] = 1
        root[v][u] = -1
    matrix = root
    for k in MIDDLE:
        matrix = mut(matrix, k)
    return root, matrix


def lp_classes(matrix):
    # For each orientation, union the legal vertices of all its representatives.
    classes = {}
    for order in permutations(range(N)):
        legal = classes.setdefault(orient(matrix, order), set())
        for k in order:
            if plus_ok(matrix, order, k) is not None or minus_ok(matrix, order, k) is not None:
                legal.add(k)
    return len(classes), {edges for edges, legal in classes.items() if len(legal) == N}


def representatives(edges, order=(), todo=frozenset(TOPO)):
    if not todo:
        yield order
        return
    for k in todo:
        if all((v, k) not in edges for v in todo):
            yield from representatives(edges, order + (k,), todo - {k})


def advance(matrix, states, k):
    result = mut(matrix, k)
    next_states = set()
    for edges in states:
        for order in representatives(edges):
            for test in (plus_ok, minus_ok):
                end = test(matrix, order, k)
                if end is None:
                    continue
                moved = list(order)
                if end != k:
                    moved.remove(k)
                    moved.insert(moved.index(end) + int(test is plus_ok), k)
                next_states.add(orient(result, moved))
    return result, next_states


def accepts(matrix, edges, word):
    states = {edges}
    for k in word:
        matrix, states = advance(matrix, states, k)
        if not states:
            return False
    return any(all(advance(matrix, {alpha}, k)[1] for k in TOPO) for alpha in states)


def pair_word(high, low):
    names = {4: high, 3: low}
    other, = set(MIDDLE) - {high, low}
    return (other,) + tuple(names.get(k, k) for k in WORD)


def seed_certificate(root, matrix, heights):
    # Start at an acyclic root with the two levels reversed. The sink sweep
    # and middle mutations are performed on the full extended matrix.
    level = list(heights)
    for k in MIDDLE:
        level[k] = max(heights[i] for i in LEFT)
    initial = [[value if level[i] == level[j] else -value for j, value in enumerate(row)]
               for i, row in enumerate(root)]
    assert is_acyclic(initial)
    extended = initial + [[int(i == j) for j in range(N)] for i in range(N)]
    sweep = tuple(k for k in reversed(TOPO) if not level[k])
    for k in sweep + MIDDLE:
        extended = mutX(extended, k, N)
    assert extended[:N] == matrix
    columns = list(zip(*extended[N:]))
    E = euler(initial)
    gram = [[sum(u[i] * E[i][j] * v[j] for i in TOPO for j in TOPO)
             for v in columns] for u in columns]
    edges = frozenset((i, j) for i in TOPO for j in TOPO if i != j and gram[i][j])
    signs = [1 if sum(col) > 0 else -1 for col in columns]
    assert all(min(s * entry for entry in col) >= 0 for s, col in zip(signs, columns))
    assert all(gram[i][i] == 1 for i in TOPO)
    assert all(gram[j][i] - gram[i][j] == matrix[i][j] for i in TOPO for j in TOPO)
    assert all(signs[i] >= signs[j] for i, j in edges)
    assert all(gram[i][j] < 0 for i, j in edges if signs[i] == signs[j])
    return edges


def height_classes(matrix):
    # Normalize by min h = 0. The reference is MIDDLE, LEFT, RIGHT.
    base = orient(matrix, MIDDLE + LEFT + RIGHT)
    classes = {}
    for h in product((0, 1), repeat=N):
        if min(h) or any(h[i] > h[j] for i, j in base):
            continue
        edges = frozenset((i, j) if h[i] == h[j] else (j, i) for i, j in base)
        assert edges not in classes
        classes[edges] = h
    return classes


def main():
    root, matrix = example()
    total, lp = lp_classes(matrix)
    classes = height_classes(matrix)
    assert set(classes) == lp
    words = {(x, y): pair_word(x, y) for x, y in permutations(MIDDLE, 2)}
    outcomes = Counter()
    for edges, h in classes.items():
        failed = {pair for pair, word in words.items() if not accepts(matrix, edges, word)}
        expected = {(x, y) for x, y in words if h[x] > h[y]}
        assert failed == expected, (h, failed, expected)
        outcomes['failed words'] += len(failed)
        if failed:
            outcomes['mixed rejected'] += 1
        else:
            assert seed_certificate(root, matrix, h) == edges
            outcomes['seed certified'] += 1
    print('rank', N, 'permutations', 40320, 'classes', total, 'LP', len(lp))
    print('words', len(words), 'length', len(WORD) + 1, 'class-word pairs', len(lp) * len(words))
    print(dict(outcomes))
    print('OK')


if __name__ == '__main__':
    main()
