"""Optimize G(x) for exceptional fillings (x,1) of Dynkin blocks.

For optimum, entry r[i] counts arrows from i to a common sink of dimension one.
For optimum_mixed, r_in and r_out count arrows entering and leaving the blocks.
The proof and sign conventions are in P11-REGULAR.md.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _dot, _mv
from p11_perp import ma


def _disk(source, target, colors=1):
    """Optimize disk scores, using monochromatic blocks for several colors.

    With several colors, first minimize the number of blocks. Each closing
    edge pays a penalty larger than any possible difference of edge sums.
    """
    penalty = 0
    if colors > 1:
        penalty = 1 + 2 * sum(map(abs, source)) * max(map(abs, target))
    n = len(source)
    # closed[l][r] uses a half-open interval. chain[l][j] keeps the block
    # starting at l open up to member j, filling all intervening gaps.
    closed = [[0] * (n + 1) for _ in range(n + 1)]
    chain = [[0] * n for _ in range(n)]
    last = [[0] * (n + 1) for _ in range(n)]
    previous = [[0] * n for _ in range(n)]
    for left in reversed(range(n)):
        for j in range(left, n):
            if j > left and (j - left) % colors == 0:
                chain[left][j], previous[left][j] = max(
                    (chain[left][i] + closed[i + 1][j] + source[i] * target[j], i)
                    for i in range(left, j, colors))
            closed[left][j + 1], last[left][j + 1] = max(
                (chain[left][i] + source[i] * target[left] + closed[i + 1][j + 1] - penalty, i)
                for i in range(left, j + 1, colors))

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
    return _root_coordinates([a - b for a, b in zip(source, image)], fork)


def _root_coordinates(differences, fork):
    """Convert doubled Euclidean coordinates to simple-root coordinates."""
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


def _compose(left, right):
    """Composition of signed permutations in column notation."""
    return [_axis(left, j) for j in right]


def _inverse(perm):
    inv = [0]*len(perm)
    for i, j in enumerate(perm, 1):
        inv[abs(j)-1] = i if j > 0 else -i
    return inv


def _triple(cycle, weights):
    """Optimize three additive signed-axis costs when the product is one positive cycle."""
    n = len(cycle)
    axes = [1]
    for _ in range(n-1):
        axes.append(_axis(cycle, axes[-1]))
    assert _axis(cycle, axes[-1]) == 1 and len(set(map(abs, axes))) == n
    source = [_axis(row, i) for i in axes for row, _ in weights]
    target = [_axis(col, i) for i in axes for _, col in weights]
    _, mapping = _disk(source, target, 3)
    result = []
    inv = _inverse(axes)
    for color in range(3):
        images = [axes[j // 3] for j in mapping[color::3]]
        result.append(_compose(images, inv))
    assert _compose(result[0], _compose(result[1], result[2])) == cycle
    return result


def _triples(coxeter, weights, fork):
    if not fork:
        yield _triple(coxeter, weights)
        return
    # Every reduced word touches the negative singleton. Rotate factors to
    # put a factor containing such a reflection first, then peel it off.
    n = len(coxeter)
    fixed = next(i for i, j in enumerate(coxeter) if j == -i-1)
    inv = _inverse(coxeter)
    weights = list(weights)
    for turn in range(3):
        source, target = weights[0]
        for i in range(n):
            if i == fixed:
                continue
            for sign in (1, -1):
                t = list(range(1, n+1))
                t[fixed], t[i] = sign*(i+1), sign*(fixed+1)
                reduced = [(source, _compose(target, t)), *weights[1:]]
                triple = _triple(_compose(t, coxeter), reduced)
                triple[0] = _compose(t, triple[0])
                for _ in range(turn):
                    last = triple.pop()
                    triple.insert(0, _compose(coxeter, _compose(last, inv)))
                yield triple
        # The moved factor is c^{-1} a c, so change both cost vectors by c^{-1}.
        weights = weights[1:] + [(_compose(source, coxeter), _compose(target, coxeter))]


def _mixed_classical(order, incoming, outgoing, objective, fork):
    c = _canonical_product(order, fork)
    lam = _weight(incoming, fork)
    mu = _weight(outgoing, fork)
    g = _weight(objective, fork)
    # Maximize <mu,d c^{-1} lam> first, then <lam,a g> + <g,b mu>.
    scale = 1 + 2 * sum(map(abs, g)) * (max(map(abs, lam)) + max(map(abs, mu)))
    weights = [(g, lam), (mu, g), (_compose(lam, c), [scale*x for x in mu])]
    best = 0
    witness = (0,)*len(order)
    for a, b, last in _triples(c, weights, fork):
        w = _compose(a, b)
        assert _compose(w, last) == c
        if _dot(lam, _compose(mu, _inverse(w))) != _dot(lam, mu):
            continue
        first = _compose(lam, a)
        second = _compose(mu, _inverse(b))
        diff = [l + r - i - j for l, r, i, j in zip(lam, mu, first, second)]
        value = _dot(g, diff)
        if value < best:
            best = value
            witness = _root_coordinates(diff, fork)
    assert best == 4*_dot(objective, witness)
    return witness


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


def _reflection_interval(euler, rows):
    """Yield w, its (1-w) C^{-1} r for each row r, and its lower covers."""
    cartan = ma.sym(euler)
    roots = [(root, _mv(cartan, root)) for root in _roots(cartan)]
    inverse = ma.int_inverse(euler)
    c = tuple(tuple(-x for x in row) for row in ma.mat_mul(inverse, ma.transpose(euler)))
    todo = [(c, [_mv(inverse, r) for r in rows])]
    seen = {c: 0}
    while todo:
        matrix, vectors = todo.pop()
        basis = _moved_space(matrix)
        children = []
        for root, covector in roots:
            if not _contains(basis, root):
                continue
            # Replace w by s_root w. Update x=(1-w) C^{-1}r without division.
            change = [sum(a * b for a, b in zip(covector, col)) for col in zip(*matrix)]
            child = tuple(tuple(a - coeff * b for a, b in zip(row, change)) if coeff else row
                          for coeff, row in zip(root, matrix))
            if child not in seen:
                seen[child] = len(seen)
                updated = []
                for vector, r in zip(vectors, rows):
                    scale = _dot(root, r) - _dot(covector, vector)
                    updated.append(tuple(a + scale*b for a, b in zip(vector, root)))
                todo.append((child, updated))
            children.append(seen[child])
        yield seen[matrix], matrix, vectors, children


def _reflection_candidates(euler, exits):
    for _, _, vectors, _ in _reflection_interval(euler, [exits]):
        yield vectors[0]


def _mixed_reflections(euler, incoming, outgoing, g):
    """Use the finite interval directly in bounded rank."""
    combined = [i+j for i, j in zip(incoming, outgoing)]
    covers, inverse, movement, costs, admissible = {}, {}, {}, {}, {}
    for index, w, (out, total), children in _reflection_interval(euler, [outgoing, combined]):
        covers[index] = children
        inverse[index] = ma.int_inverse(w)
        costs[index] = _mv(ma.transpose(inverse[index]), g)
        movement[index] = total
        if _dot(incoming, out) == 0:
            admissible[index] = out
    # For a <= w compute a^{-1} ((1-w)mu - (1-a)(lambda+mu)).
    best = 0
    result = (0,)*len(euler)
    for index, out in admissible.items():
        seen, stack = {index}, [index]
        while stack:
            a = stack.pop()
            diff = [x-y for x, y in zip(out, movement[a])]
            value = _dot(costs[a], diff)
            if value < best:
                best = value
                result = _mv(inverse[a], diff)
            for child in covers[a]:
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
    return result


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
    return optimum_mixed(euler, [0]*len(euler), exits, objective)


def optimum_mixed(euler, r_in, r_out, g):
    """Minimize g*x for exceptional (x,1). The mark sends r_in and receives r_out."""
    n = len(euler)
    if any(len(row) != n for row in (*euler, r_in, r_out, g)):
        raise ValueError('Inconsistent dimensions')
    if any(r < 0 for r in (*r_in, *r_out)):
        raise ValueError('Arrow counts must be nonnegative')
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
        incoming = [r_in[i] for i in vertices]
        outgoing = [r_out[i] for i in vertices]
        objective = [g[i] for i in vertices]
        if not any(outgoing):
            sub = ma.transpose(sub)
            outgoing, incoming = incoming, outgoing
        if not any(outgoing):
            continue
        if kind == 'E':
            if any(incoming):
                vector = _mixed_reflections(sub, incoming, outgoing, objective)
            else:
                vector = min(_reflection_candidates(sub, outgoing), key=lambda x: _dot(objective, x))
        else:
            edges = [(i, j) for i, row in enumerate(sub) for j, x in enumerate(row) if x < 0]
            order = ma.linear_extension(len(part), edges)
            if any(incoming):
                vector = _mixed_classical(order, incoming, outgoing, objective, kind == 'D')
            else:
                vector = _classical(order, outgoing, objective, kind == 'D')
        assert min(vector) >= 0
        assert _dot(vector, _mv(sub, vector)) == _dot(vector, incoming) + _dot(vector, outgoing)
        for i, x in zip(vertices, vector):
            answer[i] = x
    return _dot(answer, g), tuple(answer)
