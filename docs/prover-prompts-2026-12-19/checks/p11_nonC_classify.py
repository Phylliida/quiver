"""Reproduce the inherited pairs outside (C) and check their certificates.

See P11-REGULAR.md, 'Where the multiplicity bound can fail'.  The labels of a
sample are (ambient rank, qualifying input number, first label, second label).
The general cone test returns None when neither exclusion applies.
"""

from collections import Counter
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_condition_c import decide
from p11_fixed import _dot, _mv
from p11_fixed_compare import random_inputs
from p11_mixed_indep_check import dim_end
from p11_support import perpendicular, small_root, two_sided
from p11_transjective import _data, ma


SAMPLES = ((843, 180, 4), (713, 120, 5), (718, 90, 6), (415, 140, 7), (416, 110, 8))
THREE_VERTEX_WITNESSES = {
    (5, 34, 4, 2): (4, 1, 8),
    (6, 44, 1, 5): (0, 3, 1, 1),
    (6, 61, 3, 0): (9, 0, 1, 6),
    (6, 67, 0, 2): (0, 9, 1, 2),
    (7, 59, 4, 6): (7, 1, 0, 0, 11),
    (7, 65, 1, 3): (5, 1, 0, 0, 4),
    (8, 27, 4, 7): (1, 2, 0, 0, 0, 2),
    (8, 70, 7, 5): (0, 20, 0, 0, 1, 9),
}


def defects(euler, f, g):
    """Return the list of ordered pairs violating (C), including missing arrows."""
    pairs = []
    for i, j in permutations(range(len(f)), 2):
        required = max(f[i], 0)*max(-f[j], 0) + max(-g[i], 0)*max(g[j], 0)
        if required > -euler[i][j]:
            pairs.append((i, j))
    return pairs


def localized_sets(data, x, y, embedding, euler, f, g):
    """Find the epic evaluations and monic coevaluations by total dimensions."""
    dimension_x = sum(data['classes'][x])
    dimension_y = sum(data['classes'][y])
    sizes = [sum(column) for column in zip(*ma.mat_mul(data['simples'], embedding))]
    sources = set()
    sinks = set()
    positive_ends = set()
    for i, size in enumerate(sizes):
        if f[i] > 0:
            assert dimension_x*f[i] != size  # An isomorphism contradicts perpendicularity.
            if dimension_x*f[i] > size:
                sources.add(i)
            if all(row[i] >= 0 for row in euler):
                positive_ends.add(i)
        if g[i] > 0:
            assert dimension_y*g[i] != size
            if size < dimension_y*g[i]:
                sinks.add(i)
            if min(euler[i]) >= 0:
                positive_ends.add(i)
    assert sources | sinks <= positive_ends
    return sources, sinks, positive_ends


def remaining_decision(euler, f, g, removed):
    part = [i for i in range(len(f)) if i not in removed]
    restricted = [[euler[i][j] for j in part] for i in part]
    return decide(restricted, [f[i] for i in part], [g[i] for i in part])


def outside_condition_c(seed, count, rank, *, with_deletions=False):
    for tag, matrix, pairs in random_inputs(seed, count, rank):
        order = _data(matrix)[2]
        hom = ma.inv_unitri(ma.companion(matrix, order))
        first = {}
        for x, y in pairs:
            i, j = order.index(x), order.index(y)
            if hom[i][j] or hom[j][i]:
                continue
            if x not in first:
                first[x] = perpendicular(matrix, x)
            euler, f, g, embedding = two_sided(first[x], y)
            bad = defects(euler, f, g)
            if not bad:
                continue
            case = ((rank, tag, x, y), euler, f, g, bad)
            if with_deletions:
                sites = localized_sets(first[x], x, y, embedding, euler, f, g)
                yield case, sites
            else:
                yield case


def _candidates(f, g):
    labels = range(len(f))
    for i in labels:
        yield {i: 1}
    for row in (f, g):
        for i, j in permutations(labels, 2):
            if row[i] < 0 < row[j]:
                yield {i: row[j], j: -row[i]}

    def minor(i, j):
        return f[i]*g[j] - f[j]*g[i]

    for i, j, k in combinations(labels, 3):
        for sign in (1, -1):
            yield {i: sign*minor(j, k), j: sign*minor(k, i), k: sign*minor(i, j)}


def cone_rays(f, g):
    """Primitive nonnegative rays of the cone cut out by f <= 0 and g <= 0."""
    rays = set()
    for entries in _candidates(f, g):
        if min(entries.values()) <= 0:
            continue
        divisor = gcd(*entries.values())
        v = tuple(entries.get(i, 0)//divisor for i in range(len(f)))
        if _dot(f, v) <= 0 and _dot(g, v) <= 0:
            rays.add(v)
    return sorted(rays)


def cone_exclusion(euler, f, g):
    """Check the two rejection certificates on the union of negative supports."""
    part = [i for i in range(len(f)) if f[i] < 0 or g[i] < 0]
    left = tuple(f[i] for i in part)
    right = tuple(g[i] for i in part)
    rays = cone_rays(left, right)
    if any(all(_dot(row, x) == 0 for x in rays) for row in (left, right)):
        return 'linear'
    form = ma.sym([[euler[i][j] for j in part] for i in part])
    for i, x in enumerate(rays):
        cx = _mv(form, x)
        if any(_dot(y, cx) > 0 for y in rays[:i+1]):
            return None
    return 'Euler'


def classify(key, euler, f, g, bad):
    for i, j in bad:
        source = all(row[i] >= 0 for row in euler)
        sink = min(euler[j]) >= 0
        assert (source and f[i] > 0) or (sink and g[j] > 0), (key, i, j)
    reason = cone_exclusion(euler, f, g)
    if reason:
        return reason
    witness = small_root(euler, f, g)
    if witness is None:
        witness = THREE_VERTEX_WITNESSES[key]
        edges = [(i, j) for i, row in enumerate(euler) for j, entry in enumerate(row)
                 if witness[i] and witness[j] for _ in range(-entry)]
        # Nullity one modulo the prime gives an integral maximal minor.
        assert dim_end(witness, edges, Random(795)) == 1
    assert _dot(witness, _mv(euler, witness)) == 1
    assert _dot(f, witness) < 0 and _dot(g, witness) < 0
    return f'support {sum(x > 0 for x in witness)}'


def main():
    counts = Counter()
    deletions = Counter()
    for sample in SAMPLES:
        part = Counter()
        sample_deletions = Counter()
        for case, (sources, sinks, positive_ends) in outside_condition_c(*sample, with_deletions=True):
            key, euler, f, g, bad = case
            assert all(i in sources or j in sinks for i, j in bad)
            reason = classify(*case)
            part[reason] += 1
            exact = remaining_decision(euler, f, g, sources | sinks)
            larger = remaining_decision(euler, f, g, positive_ends)
            assert not larger or exact
            assert not exact or reason.startswith('support')
            if reason.startswith('support'):
                sample_deletions['original YES'] += 1
                sample_deletions['YES requiring localized vertex'] += not exact
                sample_deletions['YES requiring positive end'] += not larger
        print('rank', sample[2], 'pairs', sum(part.values()), dict(sorted(part.items())))
        print('deletions', dict(sample_deletions))
        counts.update(part)
        deletions.update(sample_deletions)
    print('all deletions', dict(deletions))
    assert counts == {'linear': 40, 'Euler': 55, 'support 1': 118, 'support 2': 112, 'support 3': 8}
    print('total', sum(counts.values()), dict(sorted(counts.items())), 'OK')


if __name__ == '__main__':
    main()
