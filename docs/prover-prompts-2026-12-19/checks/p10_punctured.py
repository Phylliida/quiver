"""P10 recognition on connected quivers of type D, n >= 4.

A peripheral arc (a,b) has 0 <= a < n and 2 <= b-a < n.
The two tags on a radius are distinguished by vertex label. Each radius
at a has coordinates (a,a+n).
"""

from collections import deque
from itertools import combinations

from p10_polygon import triangulation


def _sector(B, indices, root):
    """Cut away the ear of the diagonal root in the type A polygon."""
    labels = sorted(indices)
    diagonals = triangulation([[B[i][j] for j in labels] for i in labels])
    size = len(labels) + 3
    length = size - 2
    a, b = diagonals[labels.index(root)]
    if b - a == length:
        start = a
    elif b - a == 2:
        start = b
    else:
        raise ValueError('the base must bound an ear')
    arcs = {}
    for label, (i, j) in zip(labels, diagonals):
        arcs[label] = tuple(sorted(((i - start) % size, (j - start) % size)))
    return arcs, length


def _cycles(B):
    """List candidates for the ordered set of distinct spoke labels."""
    vertices = range(len(B))
    yield from combinations(vertices, 2)
    for a in vertices:
        for b in vertices:
            if B[a][b] <= 0:
                continue
            common = {c for c in vertices if B[a][c] and B[b][c]}
            for c in common:
                if B[b][c] > 0 and B[c][a] > 0:
                    yield (a, b, c)
            queue = deque([b])
            parent = {b: None}
            while queue and a not in parent:
                i = queue.popleft()
                for j in vertices:
                    if B[i][j] > 0 and j not in common and j not in parent:
                        parent[j] = i
                        queue.append(j)
            if a in parent:
                path = [a]
                while path[-1] != b:
                    path.append(parent[path[-1]])
                yield (a, *reversed(path[1:]))


def _spokes(B, cycle):
    """Attach one interval polygon to each gap in the spoke cycle."""
    n = len(B)
    expected = [[0] * n for _ in B]
    remaining = set(range(n)).difference(cycle)
    arcs = [None] * n
    start = 0
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        expected[a][b] += 1
        expected[b][a] -= 1
        arcs[a] = (start, start + n)
        bases = [i for i in remaining if B[b][i] > 0 and B[i][a] > 0]
        if not bases:
            start += 1
            continue
        if len(bases) != 1:
            raise ValueError('multiple bases in the same gap')
        base = bases[0]
        sector = {base}
        queue = [base]
        for i in queue:
            for j in remaining:
                if B[i][j] and j not in sector:
                    sector.add(j)
                    queue.append(j)
        local, length = _sector(B, sector, base)
        if length >= n:
            raise ValueError('sector too large')
        for i in sector:
            lo, hi = local[i]
            arcs[i] = (start + lo, start + hi)
            for j in sector:
                expected[i][j] = B[i][j]
        expected[b][base] = expected[base][a] = 1
        expected[base][b] = expected[a][base] = -1
        remaining.difference_update(sector)
        start += length
    if remaining or start != n or expected != B:
        raise ValueError('incompatible sectors')
    return arcs


def punctured_triangulation(B):
    """Return the arc coordinates in label order or raise ValueError."""
    B = [list(row) for row in B]
    n = len(B)
    if n < 4 or any(len(row) != n for row in B):
        raise ValueError('expected a square matrix of order at least four')
    for i in range(n):
        for j in range(n):
            if B[i][j] != -B[j][i] or B[i][j] not in (-1, 0, 1):
                raise ValueError('expected a skew-symmetric matrix with unit arrows')
    for i, j in combinations(range(n), 2):
        if B[i] == B[j]:
            try:
                arcs, length = _sector(B, set(range(n)) - {j}, i)
            except ValueError:
                continue
            arcs[j] = (0, length)
            return [arcs[v] for v in range(n)]
    for cycle in _cycles(B):
        try:
            return _spokes(B, cycle)
        except ValueError:
            continue
    raise ValueError('no punctured polygon of type D')


def _bounds(arcs):
    n = len(arcs)
    # Least r with x <= y + (rn, rn), for distinct tags at coincident
    # coordinates requiring strict inequality in at least one coordinate.
    table = [[0] * n for _ in arcs]
    for i, (a, b) in enumerate(arcs):
        for j, (c, d) in enumerate(arcs):
            if i != j:
                table[i][j] = max(1 if (a, b) == (c, d) else 0,
                                  (a-c+n-1) // n, (b-d+n-1) // n)
    return table


def tlp_type_d(B, order):
    """Decide TLP, with arbitrary lookahead or online, for type D."""
    arcs = punctured_triangulation(B)
    n = len(arcs)
    if sorted(order) != list(range(n)):
        raise ValueError('expected a permutation of the vertex labels')
    position = [0] * n
    for index, label in enumerate(order):
        position[label] = index
    bound = _bounds(arcs)
    height = [None] * n
    height[0] = 0
    queue = [0]
    for i in queue:
        for j in range(n):
            if B[i][j] > 0:
                change = int(position[i] > position[j]) - bound[i][j]
            elif B[i][j] < 0:
                change = bound[j][i] - int(position[j] > position[i])
            else:
                continue
            proposed = height[i] + change
            if height[j] is None:
                height[j] = proposed
                queue.append(j)
            elif height[j] != proposed:
                return False
    return all(height[i] - height[j] <= bound[i][j]
               for i in range(n) for j in range(n))
