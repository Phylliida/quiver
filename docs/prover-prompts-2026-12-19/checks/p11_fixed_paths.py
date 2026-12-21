"""Trace the nine stalled or initially empty None pairs of the seed-132 search.

Use the occurrence graph for the specified words. In the smaller category
verify the Hom and Ext dimensions independently by full-rank minors of the
Hom differential, and separate the Auslander-Reiten components by Euler data.
"""

from collections import Counter, deque
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tlp_orders as tlp
from p11_fixed import _dot, _mv, _perron_pairing, fixed_witness
from p11_fixed_compare import cached_orders, height_classes, random_inputs, shortest_stall
from p11_perp import perpendicular
from p11_transjective import _data, ma


def occurrences(matrix, classes, word):
    """Transport signed summand classes in the original ambient lattice."""
    current = list(range(len(matrix)))
    for time, k in enumerate((*word, None)):
        _, regular, order, edges, _ = _data(matrix)
        hom = ma.inv_unitri(ma.companion(matrix, order))
        yield time, tuple(current), regular, order, hom
        if k is None:
            break
        new = tlp.tup(tlp.mut([list(row) for row in matrix], k))
        new_edges = _data(new)[3]
        # Read the reference bit from the reversed incidences.
        bits = set()
        for i, weight in enumerate(matrix[k]):
            if weight > 0:
                bits.add(int((i, k) in edges) + int((k, i) in new_edges))
            elif weight < 0:
                bits.add(1 - int((k, i) in edges) - int((i, k) in new_edges))
        assert bits in ({0}, {1})
        sign = 1 - 2 * bits.pop()
        coefficients = [max(0, sign * b) for b in matrix[k]]
        coefficients[k] = -1
        fresh = len(matrix) + time
        classes[fresh] = _mv(ma.transpose([classes[v] for v in current]), coefficients)
        current[k] = fresh
        matrix = new


def reduced_path(matrix, x, y, word, data):
    """Reverse a shortest Hom path and replace the penultimate term by the kernel."""
    classes = data['classes'].copy()
    arcs = {}
    for time, ids, regular, order, hom in occurrences(matrix, classes, word):
        for a, i in enumerate(order):
            for b, j in enumerate(order):
                value = _dot(classes[ids[j]], _mv(data['ambient'], classes[ids[i]]))
                assert value == hom[a][b]
                if i != j and i in regular and j in regular and value > 0:
                    arcs.setdefault((ids[i], ids[j]), time)
    paths = {x: (x,)}
    queue = deque([x])
    while queue:
        i = queue.popleft()
        for a, b in arcs:
            if a == i and b not in paths:
                paths[b] = paths[a] + (b,)
                queue.append(b)
    path = paths[y]
    basis = ma.transpose([classes[x], *ma.transpose(data['simples'])])
    inverse = ma.int_inverse(basis)
    # First coordinate is chi(-, X). Subtracting it times X gives the
    # kernel class in the last term and does nothing on the preceding ones.
    coordinates = [_mv(inverse, classes[i]) for i in reversed(path[1:])]
    assert all(z[0] == 0 for z in coordinates[:-1]) and coordinates[-1][0] > 0
    times = [arcs[a, b] for a, b in zip(path, path[1:])]
    print('  occurrence path', path, 'times', times)
    return [z[1:] for z in coordinates]


def quasi_simple_pairing(spectral, v):
    """Certify a regular quasi-simple and return a translation invariant."""
    assert len(v) == 4 and min(v) >= 0
    assert _dot(v, _mv(spectral.U, v)) == 1
    assert _perron_pairing(spectral, spectral.ym, v) == 1
    assert _perron_pairing(spectral, spectral.yp, v) == -1
    # In rank four an exceptional regular module has quasi-length at most
    # two. At length two, (I + Psi) u = v for a nonnegative integral u.
    psi = spectral.c
    matrix = [[q + int(i == j) for j, q in enumerate(row)] for i, row in enumerate(psi)]
    det = ma.frac_det(matrix)
    assert det
    for j in range(len(v)):
        replaced = [row[:j] + [entry] + row[j+1:] for row, entry in zip(matrix, v)]
        coordinate = ma.frac_det(replaced) / det
        if coordinate < 0 or coordinate.denominator != 1:
            break
    else:
        raise AssertionError(('quasi-length two not excluded', v))
    return _dot(v, _mv(spectral.U, _mv(psi, _mv(psi, v))))


def certified_dimensions(euler, u, v, *, forced_hom=0):
    """Match a rank lower bound by specialization with an upper bound.

    A nonzero minor modulo 1009 is nonzero over Q. Since exceptional classes
    have dense open orbits, the maximum rank holds for their representatives.
    A proven Hom lower bound reduces the upper bound on column rank.
    """
    prime = 1009
    rng = Random(628)
    offsets = []
    columns = 0
    for s, t in zip(u, v):
        offsets.append(columns)
        columns += s * t
    rows = []
    for i, euler_row in enumerate(euler):
        for j, entry in enumerate(euler_row):
            for _ in range(-entry):
                # For i -> j the block is V_ij F_i - F_j U_ij.
                target = [[rng.randrange(prime) for _ in range(v[i])] for _ in range(v[j])]
                source = [[rng.randrange(prime) for _ in range(u[i])] for _ in range(u[j])]
                for a in range(v[j]):
                    for b in range(u[i]):
                        row = [0] * columns
                        for c in range(v[i]):
                            row[offsets[i] + c*u[i] + b] = target[a][c]
                        for c in range(u[j]):
                            row[offsets[j] + a*u[j] + c] = -source[c][b]
                        rows.append(row)
    rank = 0
    for j in range(columns):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j] % prime), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        inverse = pow(rows[rank][j], -1, prime)
        for i in range(rank + 1, len(rows)):
            multiple = rows[i][j] * inverse % prime
            if multiple:
                rows[i] = [(a - multiple*b) % prime for a, b in zip(rows[i], rows[rank])]
        rank += 1
    assert rank == min(columns - forced_hom, len(rows)), (u, v, rank, columns, len(rows))
    assert columns - len(rows) == _dot(u, _mv(euler, v))
    return columns - rank, len(rows) - rank


def verify(tag, matrix, x, y, word):
    print('input', tag, 'pair', (x, y), 'word', word)
    data = perpendicular(matrix, x)
    path = reduced_path(matrix, x, y, word, data)
    euler = data['euler']
    quiver = [[euler[j][i] - v for j, v in enumerate(row)] for i, row in enumerate(euler)]
    assert len(euler) == 4 and ma.is_connected(quiver)
    spectral = ma.ExactOrder(quiver, range(4), dominance=False)
    assert spectral.type == 'wild'
    pairing = [quasi_simple_pairing(spectral, v) for v in path]
    assert min(pairing) > 0 and len(set(pairing)) == len(pairing)
    values = [_dot(data['f'], v) for v in path]
    assert min(values[:-1]) >= 0 and values[-2] == 0 and values[-1] < 0
    print('  reduced classes', path, 'second pairings', pairing, 'f', values)
    for i, (u, v) in enumerate(zip(path, path[1:])):
        hom, ext = certified_dimensions(euler, u, v)
        reverse_hom, reverse_ext = certified_dimensions(euler, v, u)
        assert hom > 0 and reverse_hom == ext == reverse_ext == 0
        print('  step', i + 1, 'Hom', hom, 'Ext', ext, 'reverse Ext', reverse_ext,
              'target f', values[i + 1])
    if len(path) > 2:
        source, middle, target = path
        # By Happel–Ringel each nonzero step is mono or epi. Total dimensions
        # force an epimorphism followed by a monomorphism. Their composite
        # is nonzero, so the forward differential has nullity at least one.
        assert sum(source) > sum(middle) < sum(target)
        forward = certified_dimensions(euler, source, target, forced_hom=1)
        backward = certified_dimensions(euler, target, source)
        assert forward == (1, 3) and backward == (0, 7)
        print('  direct endpoints (Hom, Ext) forward', forward, 'reverse', backward)
    return len(path) - 1


def main():
    lengths = Counter()
    for tag, matrix, pairs in random_inputs(132, 50, 5):
        classes = list(height_classes(matrix, _data(matrix)[3]))
        for x, y in pairs:
            if fixed_witness(matrix, x, y)['verdict'] is not None:
                continue
            starts = [a for a, p in classes if p[x] > p[y]]
            word = shortest_stall(matrix, starts, x, 5)
            if word is not None:
                lengths[verify(tag, matrix, x, y, word)] += 1
    assert lengths == {1: 8, 2: 1}
    print('reduced path lengths', dict(lengths), 'OK')


if __name__ == '__main__':
    with patch.object(tlp, 'reps', cached_orders):
        main()
