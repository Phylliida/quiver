"""Fixed exterior with possible cycles through a single collapsed vertex.

Input G is the inherited row chi(-,Y) of P11-REGULAR. Each induced acyclic
subquiver must admit the one-sign test, and for p=G[u]>0 with an outgoing
arrow, each G-negative vertex i needs at least -p*G[i] arrows i -> u.
A sufficient numerical hypothesis is m_ij >= max(-G[i],0)*max(G[j],0)
for all distinct i,j, as for contraction of a simple Y on each acyclic set.

cyclic_fixed_exterior returns (True, dimension_vector) or (False, None).
A positive vector comes from a preinjective slice or a finite Dynkin list.
The coordinate at the mark can be larger than one.
"""

from collections import deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_slices import ma, _finite_type, _mv


def _matrix(n, arrows):
    counts = [[0] * n for _ in range(n)]
    for edge in arrows:
        source, target, *weights = edge
        if len(weights) > 1 or not (0 <= source < n and 0 <= target < n):
            raise ValueError('Expected pairs or weighted triples on labels 0,...,n-1')
        weight = weights[0] if weights else 1
        if weight < 0 or source == target:
            raise ValueError('Expected nonnegative arrow counts and no loops')
        counts[source][target] += weight
    return counts


def _acyclic(counts, vertices):
    edges = [(i, j) for i in vertices for j in vertices if counts[i][j]]
    return ma.linear_extension(len(counts), edges) is not None


def _negative_vectors(counts, row, vertices):
    """Enumerate the one-sign list componentwise, in original coordinates."""
    labels = sorted(vertices)
    sub = [[counts[i][j] for j in labels] for i in labels]
    for component in ma.components(ma.sym(sub)):
        part = [labels[i] for i in component]
        if all(row[i] >= 0 for i in part):
            continue
        euler = [[int(i == j) - counts[i][j] for j in part] for i in part]
        inverse = ma.int_inverse(euler)
        advance = [[-x for x in values] for values in ma.mat_mul(inverse, ma.transpose(euler))]
        current = ma.transpose(inverse)  # injective columns, one vector per row
        d = len(part)
        finite = _finite_type(euler)
        level = 0
        while current and (finite or level <= 4*d*d + d):
            for vector in current:
                if sum(x*row[i] for i, x in zip(part, vector)) < 0:
                    full = [0]*len(row)
                    for i, x in zip(part, vector):
                        full[i] = x
                    yield tuple(full)
            translated = (_mv(advance, vector) for vector in current)
            current = [vector for vector in translated if min(vector) >= 0]
            level += 1


def _tree_paths(counts, vertices, root):
    """Unique paths to the negative vertex of the active tree."""
    paths = {root: {root}}
    queue = deque([root])
    while queue:
        i = queue.popleft()
        for j in vertices - paths.keys():
            if counts[i][j] or counts[j][i]:
                paths[j] = paths[i] | {j}
                queue.append(j)
    if len(paths) != len(vertices):
        raise ValueError('Disconnected active set in the positive-mark case. Check G.')
    return paths


def cyclic_fixed_exterior(n, arrows, G, u):
    """Decide the inherited one-sign problem with mark u. See the module docstring."""
    if len(G) != n or not 0 <= u < n:
        raise ValueError('Inconsistent number of vertices or invalid mark')
    counts = _matrix(n, arrows)
    block = set(range(n)) - {u}
    if not _acyclic(counts, block):
        raise ValueError('Deleting the mark must give an acyclic quiver')
    if G[u] < 0:
        return True, tuple(int(i == u) for i in range(n))

    def test(subset):
        vertices = subset | {u}
        if not _acyclic(counts, vertices):
            return None
        return next((v for v in _negative_vectors(counts, G, vertices) if v[u]), None)

    outside = {i for i in block if counts[u][i] and not counts[i][u]}
    core = {i for i in block if not counts[u][i]}
    hit = test(core)
    if hit or not outside:
        return hit is not None, hit
    for b in sorted(outside):
        hit = test({b})
        if hit:
            return True, hit
    active = set()
    for vector in _negative_vectors(counts, G, core):
        active.update(i for i in core if vector[i])
    if not active:
        return False, None
    if G[u] > 0:
        negative = [i for i in core if G[i] < 0]
        if len(negative) != 1 or G[negative[0]] != -1 or counts[negative[0]][u] != G[u]:
            raise ValueError('The required positive-mark inequalities failed. Check G.')
        paths = _tree_paths(counts, active, negative[0])
    for b in sorted(outside):
        heads = {i for i in active if counts[b][i]}
        hit = test((active - heads) | {b})
        if hit:
            return True, hit
        if not heads:
            continue
        if G[u] == 0:
            hit = test(active | {b})
            if hit:
                return True, hit
        else:
            for i in sorted(heads):
                hit = test(paths[i] | {b})
                if hit:
                    return True, hit
    return False, None
