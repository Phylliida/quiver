"""TLP recognition for connected affine A quivers, including the Kronecker pair.

The core is a cyclic list of bridge labels. The two directions around it
correspond to the two boundary components. A sector of length l accounts
for l - 1 peripheral labels. Indices start at zero.
"""

from collections import deque
from itertools import combinations

from p10_punctured import _sector


def _cores(matrix):
    """Enumerate possible cores, including the two-step and three-step cases."""
    vertices = range(len(matrix))
    for i, j in combinations(vertices, 2):
        if abs(matrix[i][j]) == 2:
            yield (i, j)
            return
    for a, b in combinations(vertices, 2):
        if not matrix[a][b]:
            continue
        common = {i for i in vertices if matrix[a][i] and matrix[b][i]}
        for c in common:
            if c > b:
                yield (a, b, c)
        # A larger core returns along a path avoiding the bases at ab.
        queue = deque([b])
        parent = {b: None}
        while queue and a not in parent:
            i = queue.popleft()
            for j in vertices:
                if i == b and j == a:
                    continue
                if matrix[i][j] and j not in parent and j not in common:
                    parent[j] = i
                    queue.append(j)
        if a in parent:
            path = [a]
            while path[-1] != b:
                path.append(parent[path[-1]])
            yield tuple(path)


def _attach(matrix, core):
    """Recover the boundary lists and the degree reference for a given core."""
    n = len(matrix)
    expected = [[0] * n for _ in matrix]
    reference = [[0] * n for _ in matrix]
    remaining = set(range(n)).difference(core)
    steps = [0, 0]
    peripheral = [set(), set()]
    for i, j in zip(core, core[1:] + core[:1]):
        direction = int(matrix[i][j] < 0)
        steps[direction] += 1
        tail, head = (j, i) if direction else (i, j)
        expected[tail][head] += 1
        expected[head][tail] -= 1
        bases = [k for k in remaining if matrix[k][tail] > 0 and matrix[head][k] > 0]
        if not bases:
            continue
        if len(bases) > 1 and len(core) > 2:
            raise ValueError('too many sector bases at a core edge')
        base = min(bases)
        sector = {base}
        queue = [base]
        for k in queue:
            for l in remaining:
                if matrix[k][l] and l not in sector:
                    sector.add(l)
                    queue.append(l)
        arcs, _ = _sector(matrix, sector, base)
        for k in sector:
            for l in sector:
                expected[k][l] = matrix[k][l]
                if matrix[k][l] > 0 and arcs[k] > arcs[l]:
                    reference[k][l] = 1
        expected[base][tail] = expected[head][base] = 1
        expected[tail][base] = expected[base][head] = -1
        reference[head][base] = 1
        peripheral[direction].update(sector)
        remaining.difference_update(sector)
    if not all(steps) or remaining or expected != matrix:
        raise ValueError('incompatible core or sectors')
    sizes = [steps[i] + len(peripheral[i]) for i in range(2)]
    return reference, peripheral, sizes


def annulus(B):
    """Return core, degree reference, peripheral label sets and boundary sizes."""
    matrix = [list(row) for row in B]
    n = len(matrix)
    if n < 2 or any(len(row) != n for row in matrix):
        raise ValueError('expected a square matrix of order at least two')
    for i in range(n):
        for j in range(n):
            if matrix[i][j] != -matrix[j][i] or matrix[i][j] not in (-2, -1, 0, 1, 2):
                raise ValueError('expected skew symmetry and weights at most two')
    for core in _cores(matrix):
        try:
            return (core, *_attach(matrix, core))
        except ValueError:
            continue
    raise ValueError('no affine A annulus')


def tlp_affine_a(B, order):
    """Decide literal TLP for affine A. Raise ValueError outside this family."""
    core, reference, peripheral, sizes = annulus(B)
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
    if max(height) - min(height) > 1:
        return False
    bridge_min = min(height[i] for i in core)
    for side, size in zip(peripheral, sizes):
        levels = {height[i] for i in side}
        if any(p > bridge_min for p in levels):
            return False
        if size >= 4 and len(levels) > 1:
            return False
    return True
