"""Test one specified word, with lookahead and an LP endpoint, on a mutation-acyclic input.

Indices are zero-based. The graph of P11-REGULAR applies when the heights
are binary with every transjective height one. The other cases use the
P10 projection for prescribed windings, or direct precedence constraints.
"""

from operator import index

from p10_projection import Projection
from p11_transjective import _data, ma


def _forget(arcs, k):
    """Eliminate one occurrence while preserving reachability among the others."""
    incoming_bit = 1 << k
    successors = arcs[k] & ~incoming_bit
    for i, row in enumerate(arcs):
        if row & incoming_bit:
            arcs[i] = (row & ~incoming_bit) | successors
    arcs[k] = 0


def _regular_test(matrix, heights, word):
    """Use a bit matrix on current occurrences and the two fixed height values."""
    n = len(matrix)
    high, low = n, n + 1
    arcs = [0] * (n + 2)
    for i in _data(matrix)[1]:
        if heights[i]:
            arcs[high] |= 1 << i
        else:
            arcs[i] |= 1 << low

    for step in range(len(word) + 1):
        _, regular, _, edges, forced = _data(matrix)
        last = step == len(word)
        # On regular pairs the extra final constraints in `forced` are
        # precisely the reversed two-path comparisons from the LP test.
        for i, j in (forced if last else edges):
            if i in regular and j in regular:
                arcs[i] |= 1 << j
        if last:
            break
        k = word[step]
        _forget(arcs, k)
        matrix = tuple(map(tuple, ma.mutate(matrix, k)))

    for k in regular:
        _forget(arcs, k)
    return not (arcs[high] & (1 << low))


def _representative(matrix, edges, k, plus):
    """A wiggle representative allowing this move, for any cycle windings."""
    incoming = [i for i, value in enumerate(matrix[k]) if value < 0]
    outgoing = [i for i, value in enumerate(matrix[k]) if value > 0]
    if plus:
        if any((j, k) in edges for j in outgoing):
            return None
        incoming = [i for i in incoming if (k, i) in edges]
    else:
        if any((k, i) in edges for i in incoming):
            return None
        outgoing = [j for j in outgoing if (j, k) in edges]
    extra = {(j, i) for j in outgoing for i in incoming}
    return ma.linear_extension(len(matrix), edges | extra)


def _direct_test(matrix, order, word):
    states = {ma.orientation(matrix, order)}
    for k in word:
        next_matrix = ma.mutate(matrix, k)
        successors = set()
        for edges in states:
            for plus in (True, False):
                rep = _representative(matrix, edges, k, plus)
                if rep is None:
                    continue
                moved = list(rep)
                crossed = [j for j in moved if (matrix[k][j] > 0 if plus else matrix[k][j] < 0)]
                if crossed:
                    moved.remove(k)
                    if plus:
                        moved.insert(moved.index(crossed[-1]) + 1, k)
                    else:
                        moved.insert(moved.index(crossed[0]), k)
                successors.add(ma.orientation(next_matrix, moved))
        if not successors:
            return False
        matrix, states = next_matrix, successors
    return any(all(any(_representative(matrix, edges, k, sign) is not None
                       for sign in (True, False)) for k in range(len(matrix)))
               for edges in states)


def _component_test(matrix, order, word):
    if len(matrix) == 1:
        return True
    try:
        transjective, _, _, edges, _ = _data(matrix)
    except ValueError:
        # Finite and affine components have no wild Perron reference.
        transjective = None
        edges = ma.orientation(matrix, ma.winding_order(matrix))
    flip = ma.flip_potential(matrix, edges, ma.orientation(matrix, order))
    if flip is None:
        return _direct_test(matrix, order, word)
    heights = tuple(max(flip) - value for value in flip)
    if (transjective is not None and max(heights) <= 1
            and (min(heights) == max(heights) or all(heights[i] for i in transjective))):
        if max(heights) == 0:
            heights = (1,) * len(matrix)
        return _regular_test(matrix, heights, word)
    projection = Projection.start(matrix, order)
    for k in word:
        projection = projection.step(k)
        if projection is None:
            return False
    return projection.accepts()


def word_test(B, order, word):
    """Return whether some sign/wiggle realization of this word ends LP."""
    matrix = tuple(tuple(map(index, row)) for row in B)
    ma.check_skew(matrix)
    order = tuple(map(index, order))
    word = tuple(map(index, word))
    if sorted(order) != list(range(len(matrix))):
        raise ValueError('Expected a permutation of 0,...,n-1')
    if any(k < 0 or k >= len(matrix) for k in word):
        raise ValueError('Mutation index out of range')
    for component in ma.components(matrix):
        local = {label: i for i, label in enumerate(component)}
        block = tuple(tuple(matrix[i][j] for j in component) for i in component)
        local_order = tuple(local[i] for i in order if i in local)
        local_word = tuple(local[i] for i in word if i in local)
        if not _component_test(block, local_order, local_word):
            return False
    return True
