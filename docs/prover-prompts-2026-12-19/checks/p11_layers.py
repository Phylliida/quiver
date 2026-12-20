"""Recognize the wild family of P11-LAYERS and test orders on its members."""

from operator import index

from p11_transjective import ma


def _layers(matrix):
    n = len(matrix)
    for u in range(n):
        left = tuple(i for i in range(n) if matrix[u][i] > 0)
        right = tuple(i for i in range(n) if matrix[u][i] < 0)
        if not left or not right:
            continue
        # A genuine outer label fails on a triangle with a middle label
        # and a label from the opposite outer layer.
        if any(matrix[i][j] < 1 + matrix[u][i] * matrix[j][u]
               for i in left for j in right):
            continue
        middle = tuple(i for i in range(n) if matrix[u][i] == 0)
        if any(matrix[i][j] for i in middle for j in middle):
            return None
        if any(matrix[p][i] <= 0 for p in middle for i in left):
            return None
        if any(matrix[j][p] <= 0 for p in middle for j in right):
            return None
        for i in left:
            for j in right:
                shortcuts = sum(matrix[p][i] * matrix[j][p] for p in middle)
                if matrix[i][j] - shortcuts < 1:
                    return None
        for side in (left, right):
            if not ma.is_acyclic([[matrix[i][j] for j in side] for i in side]):
                return None
        return left, middle, right
    return None


def layers(B):
    """Return (L, P, R) in zero-based labels, or None outside the family."""
    matrix = tuple(tuple(map(index, row)) for row in B)
    ma.check_skew(matrix)
    return _layers(matrix)


def tlp_layers(B, order):
    """Decide literal TLP on the layered family. Reject unsupported inputs with ValueError."""
    matrix = tuple(tuple(map(index, row)) for row in B)
    ma.check_skew(matrix)
    split = _layers(matrix)
    if split is None:
        raise ValueError('Expected a matrix in the family of P11-LAYERS')
    order = tuple(map(index, order))
    if sorted(order) != list(range(len(matrix))):
        raise ValueError('Expected a permutation of 0,...,n-1')
    # The reference reverses exactly the arrows from R to P.
    left, middle, right = split
    edges = {(i, j) for i, row in enumerate(matrix) for j, value in enumerate(row)
             if value > 0}
    for j in right:
        for p in middle:
            edges.remove((j, p))
            edges.add((p, j))
    flip = ma.flip_potential(matrix, edges, ma.orientation(matrix, order))
    # The complete cross layers give (1) on every triple automatically.
    return flip is not None
