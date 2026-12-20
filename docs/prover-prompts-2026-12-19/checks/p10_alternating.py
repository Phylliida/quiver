"""Exact alternating-word obstruction test for P10, using Python integers.

Input B must be mutation-acyclic, and the initial order must have the totally
proper windings. Use all_two_index_words for arbitrary walks, or
alternating_obstruction to find a failing alternating prefix.
"""


def _proper(B, cuts):
    tails = {i for i, j in cuts}
    heads = {j for i, j in cuts}
    return tails.isdisjoint(heads)


def _advance(B, states):
    """Mutate index 0 and swap indices 0,1. Each state is a set of cut arrows."""
    n = len(B)
    incoming = [i for i in range(n) if B[i][0] > 0]
    outgoing = [i for i in range(n) if B[0][i] > 0]
    M = [row.copy() for row in B]
    for i in incoming:
        for j in outgoing:
            M[i][j] += B[i][0] * B[0][j]
            M[j][i] = -M[i][j]
    for i in range(1, n):
        M[0][i] = B[i][0]
        M[i][0] = B[0][i]

    swap = [1, 0, *range(2, n)]
    successors = set()
    for cuts in states:
        old = {(i, j) for i, j in cuts if i and j and M[i][j] > 0}
        for i in incoming:
            for j in outgoing:
                if M[i][j] > 0 and ((i, 0) in cuts or (0, j) in cuts):
                    old.add((i, j))
        if all((0, j) not in cuts for j in outgoing):
            plus = old | {(0, i) for i in incoming if (i, 0) not in cuts}
            successors.add(frozenset((swap[i], swap[j]) for i, j in plus))
        if all((i, 0) not in cuts for i in incoming):
            minus = old | {(j, 0) for j in outgoing if (0, j) not in cuts}
            successors.add(frozenset((swap[i], swap[j]) for i, j in minus))
    return [[M[i][j] for j in swap] for i in swap], successors


def _positive_run(B):
    """Return a safe number of steps with constant normalized support, or None forever."""
    limit = None
    for i in range(2, len(B)):
        current, previous = B[i][0], B[1][i]
        if current == previous == 0:
            continue
        if min(current, previous) <= 0:
            return 0
        if current < previous:
            if B[0][1] > 2:
                return 0  # The transient is short for larger weights.
            steps = (current - 1) // (previous - current)
            limit = steps if limit is None else min(limit, steps)
    return limit


def _skip_affine(B, steps):
    """Advance a positive weight-two run in the continuously exchanged labels."""
    for i in range(2, len(B)):
        change = steps * (B[i][0] - B[1][i])
        B[i][0] += change
        B[0][i] -= change
        B[1][i] += change
        B[i][1] -= change


def _first_failure(B, cuts):
    """Every alternating prefix, starting at 0 with B[0][1] >= 0."""
    weight = B[0][1]
    states = {cuts}
    length = 0
    seen = set()
    while True:
        if not any(_proper(B, state) for state in states):
            return length
        if weight <= 1:
            phase = length % (4 if weight == 0 else 10)
            signature = (phase, frozenset(states))
            if signature in seen:
                return None
            seen.add(signature)
        else:
            run = _positive_run(B)
            if run is None or run > 2:
                for _ in range(2):
                    B, states = _advance(B, states)
                    length += 1
                    if not any(_proper(B, state) for state in states):
                        return length
                if run is None:
                    return None
                _skip_affine(B, run - 2)
                length += run - 2
                continue
        B, states = _advance(B, states)
        length += 1


def _starts(B, order):
    """Normalize each ordered pair by relabelling and simultaneous reversal."""
    n = len(B)
    positions = {vertex: i for i, vertex in enumerate(order)}
    for first in range(n):
        for second in range(n):
            if first == second:
                continue
            vertices = [first, second] + [i for i in range(n) if i not in (first, second)]
            # Simultaneous reversal interchanges plus and minus.
            reverse = B[first][second] < 0
            sign = -1 if reverse else 1
            matrix = [[sign * B[i][j] for j in vertices] for i in vertices]
            cuts = frozenset((i, j) for i, u in enumerate(vertices)
                             for j, v in enumerate(vertices)
                             if matrix[i][j] > 0 and (positions[u] > positions[v]) != reverse)
            yield first, second, matrix, cuts


def alternating_obstruction(B, order):
    """Find a failing alternating word, or None if all alternating words work."""
    for first, second, matrix, cuts in _starts(B, order):
        length = _first_failure(matrix, cuts)
        if length is not None:
            return first, second, length
    return None


def _backward(B, states):
    """Move one step toward the origin in normalized labels."""
    swap = [1, 0, *range(2, len(B))]

    def relabel(orders):
        return {frozenset((swap[i], swap[j]) for i, j in c) for c in orders}

    swapped = [[B[i][j] for j in swap] for i in swap]
    _, orders = _advance(swapped, relabel(states))
    return relabel(orders)


def _compressed_ray(B):
    """Keep two transitions at either end of each long stable interval."""
    positions = [B]
    if B[0][1] <= 1:
        for _ in range(3 if B[0][1] == 0 else 9):
            B, _ = _advance(B, ())
            positions.append(B)
        return positions
    while True:
        run = _positive_run(B)
        if run is None:
            for _ in range(2):
                B, _ = _advance(B, ())
                positions.append(B)
            return positions
        if run > 4:
            for _ in range(2):
                B, _ = _advance(B, ())
                positions.append(B)
            # Within this run the graph and both directions of the order
            # relation are independent of the changing arrow magnitudes.
            _skip_affine(B, run - 4)
            for _ in range(2):
                B, _ = _advance(B, ())
                positions.append(B)
        else:
            B, _ = _advance(B, ())
            positions.append(B)


def _all_walks(B, cuts):
    positions = _compressed_ray(B)
    periodic = B[0][1] <= 1
    pending = [(0, frozenset([cuts]))]
    seen = set()
    while pending:
        position, states = pending.pop()
        if (position, states) in seen:
            continue
        seen.add((position, states))
        current = positions[position]
        if not any(_proper(current, state) for state in states):
            return False
        if position + 1 < len(positions) or periodic:
            _, forward = _advance(current, states)
            pending.append(((position + 1) % len(positions), frozenset(forward)))
        if position > 0 or periodic:
            backward = _backward(current, states)
            pending.append(((position - 1) % len(positions), frozenset(backward)))
    return True


def all_two_index_words(B, order):
    """Universal proper lifting on every two-index alphabet, with lookahead.

    Precondition: B is mutation-acyclic and order passes the winding test.
    """
    return all(_all_walks(matrix, cuts) for _, _, matrix, cuts in _starts(B, order))


def tlp_rank4(B, order):
    """Exact TLP for a mutation-acyclic matrix on at most four vertices."""
    from itertools import permutations

    n = len(B)
    if n > 4 or sorted(order) != list(range(n)):
        raise ValueError('expected an order on at most four vertices')
    positions = {v: i for i, v in enumerate(order)}
    for length in range(3, n + 1):
        for cycle in permutations(range(n), length):
            if cycle[0] != min(cycle) or cycle[1] > cycle[-1]:
                continue
            if length == 4 and (B[cycle[0]][cycle[2]] or B[cycle[1]][cycle[3]]):
                continue
            edges = list(zip(cycle, cycle[1:] + cycle[:1]))
            if any(B[i][j] == 0 for i, j in edges):
                continue
            against = sum(B[i][j] < 0 for i, j in edges)
            descents = sum(positions[i] > positions[j] for i, j in edges)
            target = int(against == 0) - int(against == length)
            if descents - against != target:
                return False
    matrix = [[int(x) for x in row] for row in B]
    return all_two_index_words(matrix, order)
