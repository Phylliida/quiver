"""Recognition of TLP on connected quivers of affine type D, with n >= 5 labels."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm

from p10_punctured import _sector


def _pieces(vertices, neighbors):
    unseen = set(vertices)
    while unseen:
        queue = [unseen.pop()]
        for v in queue:
            for u in neighbors[v]:
                if u in unseen:
                    queue.append(u)
                    unseen.remove(u)
        yield set(queue)


def _signed_form(matrix, neighbors):
    """Fix a tree gauge and solve the chordless winding equations mod 2."""
    n = len(matrix)
    tree = [0]
    parent = {0: None}
    for i in tree:
        for j in neighbors[i]:
            if j not in parent:
                parent[j] = i
                tree.append(j)
    if len(tree) != n:
        raise ValueError('expected a connected matrix')
    extra = {(i, j): 0 for i, j in combinations(range(n), 2)
             if matrix[i][j] and parent[i] != j and parent[j] != i}
    for index, edge in enumerate(extra):
        extra[edge] = 1 << index
    cycles = []
    for a, b in extra:
        paths = []
        for v in (a, b):
            path = [v]
            while parent[v] is not None:
                v = parent[v]
                path.append(v)
            paths.append(path)
        left, right = paths
        while len(left) > 1 and len(right) > 1 and left[-2] == right[-2]:
            left.pop()
            right.pop()
        cycles.append(left + right[-2::-1])
    rows = {}
    while cycles:
        cycle = cycles.pop()
        m = len(cycle)
        chord = next(((i, j) for i, j in combinations(range(m), 2)
                      if 1 < j-i < m-1 and matrix[cycle[i]][cycle[j]]), None)
        if chord:
            i, j = chord
            cycles.extend([cycle[i:j+1], cycle[j:] + cycle[:i+1]])
            continue
        mask = 0
        signs = set()
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            mask ^= extra.get((min(i, j), max(i, j)), 0)
            signs.add(matrix[i][j] > 0)
        rhs = int(len(signs) == 1)
        while mask and mask.bit_length() in rows:
            other, bit = rows[mask.bit_length()]
            mask ^= other
            rhs ^= bit
        if mask:
            rows[mask.bit_length()] = (mask, rhs)
        elif rhs:
            raise ValueError('inconsistent chordless signs')
    solution = 0
    for key in sorted(rows):
        mask, rhs = rows[key]
        if (solution & mask).bit_count() % 2 != rhs:
            solution |= 1 << (key-1)
    form = [[-abs(v) for v in row] for row in matrix]
    for i in range(n):
        form[i][i] = 2
    for (i, j), bit in extra.items():
        if bit & solution:
            form[i][j] *= -1
            form[j][i] *= -1
    return form


def _profile(form):
    """Absolute primitive kernel coordinates of a corank-one form."""
    n = len(form)
    a = [[Fraction(x) for x in row] for row in form]
    pivots = []
    for j in range(n):
        i = len(pivots)
        pivot = next((t for t in range(i, n) if a[t][j]), None)
        if pivot is None:
            continue
        a[pivot], a[i] = a[i], a[pivot]
        a[i] = [x / a[i][j] for x in a[i]]
        for r in range(n):
            if i != r and a[r][j]:
                a[r] = [x - a[r][j]*y for x, y in zip(a[r], a[i])]
        pivots.append(j)
    if len(pivots) != n-1:
        raise ValueError('expected corank one')
    free = next(j for j in range(n) if j not in pivots)
    den = lcm(*(row[free].denominator for row in a))
    z = [den] * n
    for i, j in enumerate(pivots):
        z[j] = int(abs(a[i][free]) * den)
    scale = gcd(*z)
    return [v // scale for v in z]


def _blocks(matrix, neighbors, cores):
    """Zero components with a labelled base, including singleton candidates for links."""
    n = len(matrix)
    for piece in _pieces(set(range(n)) - cores, neighbors):
        contacts = {i: neighbors[i] & cores for i in piece if neighbors[i] & cores}
        if len(contacts) != 1:
            raise ValueError('missing or ambiguous sector base')
        base, contact = next(iter(contacts.items()))
        if any(abs(matrix[base][i]) != 1 for i in contact):
            raise ValueError('a sector or link must have unit incidences')
        tails = frozenset(i for i in contact if matrix[base][i] > 0)
        heads = frozenset(contact - tails)
        coords, _ = _sector(matrix, piece, base)
        yield base, tails, heads, coords


def _chains(vertices, edges, tips):
    """Check whether the directed edges are disjoint paths with the given ends."""
    succ = {}
    for (i, j), weight in edges.items():
        if weight > 0:
            if weight != 1 or i in succ:
                return None
            succ[i] = j
    steps = []
    unused = set(vertices)
    for a, b in tips:
        while a in unused:
            unused.remove(a)
            if a not in succ:
                break
            steps.append((frozenset([a]), frozenset([succ[a]])))
            a = succ[a]
        else:
            return None
        if a != b:
            return None
    return steps if not unused else None


def _link_models(matrix, cores, links):
    """Remove the arrows at the ends of the chains prescribed by the links."""
    _, tails, heads, _ = links[0]
    edges = {(i, j): matrix[i][j] for i in cores for j in cores}
    if len(links) == 2:
        if len(tails) != 1 or len(heads) != 1 or links[1][1:3] != (tails, heads):
            return
        a, b = next(iter(tails)), next(iter(heads))
        edges[a, b] -= 1
        edges[b, a] += 1
        paths = _chains(cores, edges, [(a, b)])
        if paths:
            yield paths, []
    elif len(tails) == len(heads) and len(tails) in (1, 2):
        if len(tails) == 2:
            corners = [(a, b, c, d) for a, c in permutations(tails)
                       for b, d in permutations(heads)]
        else:
            corners = [(next(iter(tails)), next(iter(heads)), i, i)
                       for i in cores - tails - heads]
        for a, b, c, d in corners:
            trial = edges.copy()
            for i, j in [(a, d), (c, b)]:
                trial[i, j] -= 1
                trial[j, i] += 1
            paths = _chains(cores, trial, [(a, b), (c, d)])
            if paths:
                yield paths, []


def _spine(matrix, cells):
    """Order the separating positions along their unoriented path."""
    near = {u: [v for v in cells if v != u and matrix[min(u)][min(v)]] for u in cells}
    if any(len(v) > 2 for v in near.values()):
        return None
    first = next((u for u in cells if len(near[u]) < 2), None)
    if first is None:
        return None
    path = [first]
    for u in path:
        for v in near[u]:
            if v not in path:
                path.append(v)
    if len(path) != len(cells) or any(len(u) == 2 for u in path[1:-1]):
        return None
    return path


def _caps(matrix, path, arms):
    """Restore the canceled or closing edge to read the directed paths."""
    steps = []
    for u, v in zip(path, path[1:]):
        steps.append((u, v) if matrix[min(u)][min(v)] > 0 else (v, u))
    if len(path) == 1:
        ends = [path[0]] * (3 - len(path[0]))
    else:
        ends = [cell for cell in (path[0], path[-1]) if len(cell) == 1]
    tails = [[i for i in arms if matrix[i][min(u)] == 1] for u in ends]
    heads = [[i for i in arms if matrix[i][min(u)] == -1] for u in ends]
    if any(len(v) > 2 for v in tails + heads):
        return
    for lo, hi in product(product(*tails), product(*heads)):
        if len(set(lo+hi)) != 2*len(ends):
            continue
        edges = {(i, j): matrix[i][j] for i in arms for j in arms}
        for i, j in zip(lo, hi):
            edges[i, j] += 1
            edges[j, i] -= 1
        more = _chains(arms, edges, zip(lo, hi))
        if more is None:
            continue
        expected = {(i, j): 0 for u in path for i in u for j in arms}
        for u, a, b in zip(ends, lo, hi):
            for i in u:
                expected[i, a] = -1
                expected[i, b] = 1
        if all(matrix[i][j] == val for (i, j), val in expected.items()):
            yield steps + more, list(zip(hi, lo))


def _zero_link_models(matrix, cores, profile):
    ones = {i for i in cores if profile[i] == 1}
    twos = [frozenset([i]) for i in cores - ones]
    pairs = [frozenset([i, j]) for i, j in combinations(ones, 2) if matrix[i] == matrix[j]]
    for count in range(3):
        for folds in combinations(pairs, count):
            folded = frozenset().union(*folds)
            if len(folded) != 2*count or len(twos)+count == 0:
                continue
            path = _spine(matrix, twos + list(folds))
            if not path:
                continue
            if any(abs(matrix[min(u)][min(v)]) != 1 for u, v in zip(path, path[1:])):
                continue
            yield from _caps(matrix, path, ones - folded)


def _unit_matrix(B):
    matrix = [list(row) for row in B]
    n = len(matrix)
    if n < 5 or any(len(row) != n for row in matrix):
        raise ValueError('expected a square matrix of order at least five')
    for i in range(n):
        for j in range(n):
            if matrix[i][j] != -matrix[j][i] or matrix[i][j] not in (-2, -1, 0, 1, 2):
                raise ValueError('expected skew symmetry and weights at most two')
    return matrix


def affine_d_model(B):
    """Return core, outer peripheral labels, and reference degrees."""
    matrix = _unit_matrix(B)
    n = len(matrix)
    neighbors = [{j for j in range(n) if row[j]} for row in matrix]
    profile = _profile(_signed_form(matrix, neighbors))
    if max(profile) > 2:
        raise ValueError('unexpected radical coordinates')
    cores = {i for i in range(n) if profile[i]}
    blocks = list(_blocks(matrix, neighbors, cores))
    reference = [[0] * n for _ in matrix]
    candidates = []
    for index, (base, _, heads, coords) in enumerate(blocks):
        if len(coords) == 1:
            candidates.append(index)
        for i in heads:
            reference[i][base] = 1
        for i in coords:
            for j in coords:
                if matrix[i][j] > 0 and coords[i] > coords[j]:
                    reference[i][j] = 1
    for count in range(3 if max(profile) == 1 else 1):
        for taken in combinations(candidates, count):
            if count:
                links = [blocks[t] for t in taken]
                models = _link_models(matrix, cores, links)
            else:
                models = _zero_link_models(matrix, cores, profile)
            for steps, closing in models:
                free = set(steps)
                outer = set()
                for t, (base, tails, heads, coords) in enumerate(blocks):
                    if t not in taken:
                        if (tails, heads) not in free:
                            break
                        free.remove((tails, heads))
                        outer.update(coords)
                else:
                    for i, j in closing:
                        if matrix[i][j] > 0:
                            reference[i][j] = 1
                    return cores, outer, reference
    raise ValueError('no affine D model')


def tlp_affine_d(B, order):
    """Decide literal TLP for a connected affine D quiver, or raise ValueError."""
    core, outer, reference = affine_d_model(B)
    n = len(B)
    if sorted(order) != list(range(n)):
        raise ValueError('expected a permutation of the vertex labels')
    pos = [0] * n
    for rank, i in enumerate(order):
        pos[i] = rank
    height = [None] * n
    height[0] = 0
    queue = [0]
    for i in queue:
        for j in range(n):
            if B[i][j] > 0:
                delta = int(pos[i] > pos[j]) - reference[i][j]
            elif B[i][j] < 0:
                delta = reference[j][i] - int(pos[j] > pos[i])
            else:
                continue
            proposed = height[i] + delta
            if height[j] is None:
                height[j] = proposed
                queue.append(j)
            elif height[j] != proposed:
                return False
    core_min = min(height[j] for j in core)
    return (max(height) - min(height) <= 1
            and all(height[i] <= core_min for i in set(range(n)) - core)
            and (n <= 6 or len({height[i] for i in outer}) <= 1))
