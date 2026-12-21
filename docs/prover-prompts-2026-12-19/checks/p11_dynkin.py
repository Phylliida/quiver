"""Optimize G(x) for exceptional fillings (x,1) of one-way Dynkin blocks.

The matrix E is the Euler matrix on the blocks. Entry r[i] counts arrows
from i to the common sink of dimension one. Transpose E for a source.
The proof and sign conventions are in P11-REGULAR.md.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _dot, _mv
from p11_perp import ma


def _disk(source, target):
    """Maximize sum source[i]*target[beta(i)] over disk noncrossing permutations."""
    n = len(source)
    # closed[l][r] uses a half-open interval. chain[l][j] keeps the block
    # starting at l open up to member j, filling all intervening gaps.
    closed = [[0] * (n + 1) for _ in range(n + 1)]
    chain = [[0] * n for _ in range(n)]
    last = [[0] * (n + 1) for _ in range(n)]
    previous = [[0] * n for _ in range(n)]
    for left in reversed(range(n)):
        for j in range(left, n):
            if j > left:
                chain[left][j], previous[left][j] = max(
                    (chain[left][i] + closed[i + 1][j] + source[i] * target[j], i)
                    for i in range(left, j))
            closed[left][j + 1], last[left][j + 1] = max(
                (chain[left][i] + source[i] * target[left] + closed[i + 1][j + 1], i)
                for i in range(left, j + 1))

    beta = list(range(n))
    stack = [(0, n)]
    while stack:
        left, right = stack.pop()
        if left == right:
            continue
        j = last[left][right]
        beta[j] = left
        stack.append((j + 1, right))
        while j != left:
            i = previous[left][j]
            beta[i] = j
            stack.append((i + 1, j))
            j = i
    return closed[0][n], tuple(beta)


def _axis(vector, index):
    """Evaluate on a signed axis, with indices ±1,...,±d."""
    return vector[index - 1] if index > 0 else -vector[-index - 1]


def _canonical_product(order, fork):
    # Simple roots e_i-e_{i+1}, plus e_{d-1}+e_d in D. Right multiplication
    # by each reflection exchanges the two columns, negating them at the fork.
    size = len(order) if fork else len(order) + 1
    image = list(range(1, size + 1))
    for i in order:
        if fork and i == size - 1:
            image[-2], image[-1] = -image[-1], -image[-2]
        else:
            image[i], image[i + 1] = image[i + 1], image[i]
    return image


def _signed_optimum(coxeter, source, target, fork):
    """Return w*source maximizing target^T w source for 1 <= w <= c."""
    n = len(coxeter)
    fixed = None
    if fork:
        fixed = next(i for i, value in enumerate(coxeter, 1) if value == -i)
    m = n - int(fork)
    first = 2 if fixed == 1 else 1
    best_score = None
    for _ in range(m if fork else 1):
        axes = [first]
        for _ in range(m - 1):
            axes.append(_axis(coxeter, axes[-1]))
        assert _axis(coxeter, axes[-1]) == (-first if fork else first)
        first = _axis(coxeter, first)
        costs = [_axis(target, i) for i in axes]
        values = [_axis(source, i) for i in axes]
        for sign in ((1, -1) if fork else (1,)):
            for insert in ((False, True) if fork else (False,)):
                outgoing = values.copy()
                extra = 0
                if fork:
                    # Inserting f replaces m -> beta(m) by m -> f -> beta(m).
                    last, at_fixed = values[-1], source[fixed - 1]
                    if insert:
                        last, at_fixed = at_fixed, last
                    outgoing[-1] = sign * last
                    extra = sign * at_fixed * target[fixed - 1]
                score, beta = _disk(outgoing, costs)
                score += extra
                if best_score is not None and score <= best_score:
                    continue
                best_score = score
                result = [0] * n
                if fork:
                    result[fixed - 1] = sign * at_fixed
                for value, index in zip(outgoing, beta):
                    axis = axes[index]
                    result[abs(axis) - 1] = value if axis > 0 else -value
    assert best_score == _dot(target, result)
    return result


def _weight(row, fork):
    # Twice the Euclidean vector with the prescribed simple-root pairings.
    coords = [0] * (len(row) if fork else len(row) + 1)
    if fork:
        coords[-1] = row[-1] - row[-2]
    for i in reversed(range(len(coords) - 1)):
        coords[i] = coords[i + 1] + 2 * row[i]
    return coords


def _classical(order, exits, objective, fork):
    source = _weight(exits, fork)
    target = _weight(objective, fork)
    image = _signed_optimum(_canonical_product(order, fork), source, target, fork)
    # Recover the simple-root coordinates of (source - image)/2.
    differences = [a - b for a, b in zip(source, image)]
    partial = 0
    answer = []
    for value in differences[:-1]:
        partial += value
        answer.append(partial)
    if fork:
        assert (partial - differences[-1]) % 2 == 0
        answer[-1] = (partial - differences[-1]) // 2
        answer.append((partial + differences[-1]) // 2)
    else:
        assert partial + differences[-1] == 0
    assert all(entry >= 0 and entry % 2 == 0 for entry in answer)
    return tuple(entry // 2 for entry in answer)


def _roots(cartan):
    """One of each pair of opposite roots for a finite simply laced system."""
    roots = set(map(tuple, ma.identity(len(cartan))))
    todo = list(roots)
    while todo:
        root = todo.pop()
        for i, pairing in enumerate(_mv(cartan, root)):
            if not pairing:
                continue
            other = list(root)
            other[i] -= pairing
            other = tuple(other)
            if other[i] >= 0 and other not in roots:
                todo.append(other)
                roots.add(other)
    return roots


def _moved_space(matrix):
    """Fraction-free echelon basis for the image of 1-w."""
    basis = []
    for i, column in enumerate(zip(*matrix)):
        vector = list(column)
        vector[i] -= 1
        for pivot, row in basis:
            if vector[pivot]:
                vector = [row[pivot] * a - vector[pivot] * b for a, b in zip(vector, row)]
        if any(vector):
            basis.append((next(j for j, x in enumerate(vector) if x), vector))
    return basis


def _contains(basis, root):
    for pivot, row in basis:
        if root[pivot]:
            root = [row[pivot] * a - root[pivot] * b for a, b in zip(root, row)]
    return not any(root)


def _reflection_candidates(euler, exits):
    """Enumerate [1,c] by reflection descents. Used on E6, E7, E8 only."""
    cartan = ma.sym(euler)
    roots = [(root, _mv(cartan, root), _dot(root, exits)) for root in _roots(cartan)]
    inverse = ma.int_inverse(euler)
    c = tuple(tuple(-x for x in row) for row in ma.mat_mul(inverse, ma.transpose(euler)))
    todo = [(c, _mv(inverse, exits))]
    seen = {c}
    while todo:
        matrix, vector = todo.pop()
        yield vector
        basis = _moved_space(matrix)
        for root, covector, value in roots:
            if not _contains(basis, root):
                continue
            # Replace w by s_root w. Update x=(1-w) C^{-1}r without division.
            change = [sum(a * b for a, b in zip(covector, col)) for col in zip(*matrix)]
            child = tuple(tuple(a - coeff * b for a, b in zip(row, change)) if coeff else row
                          for coeff, row in zip(root, matrix))
            if child in seen:
                continue
            seen.add(child)
            scale = value - _dot(covector, vector)
            todo.append((child, tuple(a + scale * b for a, b in zip(vector, root))))


def _diagram(cartan):
    """Recognize ADE and return labels in the standard path or fork order."""
    n = len(cartan)
    neighbors = [[j for j, a in enumerate(row) if a < 0] for row in cartan]
    if sum(map(len, neighbors)) != 2*(n - 1):
        raise ValueError('Expected a Dynkin tree')
    branch = max(range(n), key=lambda i: len(neighbors[i]))
    if len(neighbors[branch]) <= 2:
        start = next(i for i, edges in enumerate(neighbors) if len(edges) <= 1)
        labels = [start]
        for _ in range(n - 1):
            labels.append(next(i for i in neighbors[labels[-1]] if len(labels) == 1 or i != labels[-2]))
        return 'A', labels
    if len(neighbors[branch]) != 3:
        raise ValueError('Too many neighbors for finite type')
    arms = []
    for i in neighbors[branch]:
        arm = [i]
        prev = branch
        while len(neighbors[arm[-1]]) > 1:
            if len(neighbors[arm[-1]]) != 2:
                raise ValueError('Two branches in one component')
            prev, cur = arm[-1], next(j for j in neighbors[arm[-1]] if j != prev)
            arm.append(cur)
        arms.append(arm)
    arms.sort(key=len)
    if list(map(len, arms[:2])) == [1, 1]:
        return 'D', arms[2][::-1] + [branch] + arms[0] + arms[1]
    if list(map(len, arms[:2])) == [1, 2] and len(arms[2]) in (2, 3, 4):
        return 'E', list(range(n))
    raise ValueError('Expected a Dynkin tree')


def optimum(euler, exits, objective):
    """Return (minimum, minimizing x) for Dynkin blocks with a common sink."""
    n = len(euler)
    if len(exits) != n or len(objective) != n or any(len(row) != n for row in euler):
        raise ValueError('Inconsistent dimensions')
    if any(r < 0 for r in exits):
        raise ValueError('Exit counts must be nonnegative')
    if any(x != 1 if i == j else x not in (-1, 0)
           for i, row in enumerate(euler) for j, x in enumerate(row)):
        raise ValueError('Expected an Euler matrix with simple edges')
    cartan = ma.sym(euler)
    if any(x < -1 for row in cartan for x in row):
        raise ValueError('Opposite arrows')
    answer = [0] * n
    for part in ma.components(cartan):
        kind, labels = _diagram([[cartan[i][j] for j in part] for i in part])
        vertices = [part[i] for i in labels]
        sub = [[euler[i][j] for j in vertices] for i in vertices]
        r = [exits[i] for i in vertices]
        g = [objective[i] for i in vertices]
        if kind == 'E':
            vector = min(_reflection_candidates(sub, r), key=lambda x: _dot(g, x))
        else:
            edges = [(i, j) for i, row in enumerate(sub) for j, x in enumerate(row) if x < 0]
            vector = _classical(ma.linear_extension(len(part), edges), r, g, kind == 'D')
        assert _dot(vector, _mv(sub, vector)) == _dot(vector, r)
        for i, x in zip(vertices, vector):
            answer[i] = x
    return _dot(answer, objective), tuple(answer)
