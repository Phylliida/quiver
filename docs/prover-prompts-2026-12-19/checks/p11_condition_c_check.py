"""End-to-end regression checks for the two-sign decision under (C)."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_condition_c import decide
from p11_dynkin import _roots, ma
from p11_mixed_indep_check import dim_end
from p11_residual_full_rule_check import build
from p11_support import small_root


def euler(n, edges):
    matrix = ma.identity(n)
    for i, j in edges:
        matrix[i][j] -= 1
    return matrix


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def allowed(matrix, f, g):
    return all(-matrix[i][j] >= max(f[i], 0)*max(-f[j], 0) + max(-g[i], 0)*max(g[j], 0)
               for i in range(len(f)) for j in range(len(f)) if i != j)


def check(matrix, f, g, expected, visits):
    trace = []
    actual = decide(matrix, f, g, trace=trace)
    assert actual == expected, (matrix, f, g, expected, trace)
    assert decide(ma.transpose(matrix), g, f) == expected, (matrix, f, g, 'dual')
    visits.update(trace)
    return trace


def dynkin(visits):
    total = 0
    for n, tree in [(n, [(j, j+1) for j in range(n-1)]) for n in range(1, 5)] + [
            (4, [(0, 1), (0, 2), (0, 3)])]:
        # All positive roots, independent of orientation and of the one-sign lists.
        roots = _roots(ma.sym(euler(n, tree)))
        assert len(roots) == (12 if n == 4 and (0, 3) in tree else n*(n+1)//2)
        rows = [row for row in product(range(-1, 2), repeat=n) if min(row) < 0]
        negative = {row: {x for x in roots if dot(x, row) < 0} for row in rows}
        for signs in product((0, 1), repeat=len(tree)):
            edges = [(j, i) if reverse else (i, j) for (i, j), reverse in zip(tree, signs)]
            matrix = euler(n, edges)
            for f, g in product(rows, repeat=2):
                if allowed(matrix, f, g):
                    check(matrix, f, g, bool(negative[f] & negative[g]), visits)
                    total += 1
    print('Dynkin row pairs', total, 'OK')


def kronecker(visits):
    total = 0
    rows = [row for row in product(range(-3, 4), repeat=2) if min(row) < 0]
    for m in (1, 2, 3, 4, 7, 2**100):
        matrix = [[1, -m], [0, 1]]
        for f, g in product(rows, repeat=2):
            if allowed(matrix, f, g):
                check(matrix, f, g, small_root(matrix, f, g) is not None, visits)
                total += 1
    print('Kronecker row pairs', total, 'OK')


def reflected(visits):
    counts = Counter()
    for t, w, p, q, arm in product((False, True), (False, True), (1, 2), (1, 2),
                                  ('none', 'arm_u', 'arm_v', 'conn')):
        # Undo the two endpoint reflections. The connector produces a common
        # positive vertex, so these cases also exercise the general reduction.
        edges, n = build(t, w, p, q, arm)
        f, g = [0]*n, [0]*n
        f[0] = g[5] = -1
        original = []
        for i, j in edges:
            if i == 0 and j != 1:
                f[j] += 1
            if j == 5 and i != 3:
                g[i] += 1
            original.append((j, i) if i == 0 or j == 5 else (i, j))
        expected = ((t and (q >= 2 or arm in ('arm_u', 'conn'))) or
                    (w and (p >= 2 or arm in ('arm_v', 'conn'))))
        trace = check(euler(n, original), f, g, expected, visits)
        counts['cases'] += 1
        counts['pending'] += 'pending dual' in trace
        counts['paths'] += 'two paths' in trace
    assert counts == {'cases': 64, 'pending': 8, 'paths': 48}, counts
    print('Reflected path instances', dict(counts), 'OK')


def deep_cases():
    """Yield (required trace event, E, F, G, answer) for the deep dispatch cases.

    All cases have at most seven vertices. Vertex names in the comments refer
    to the order of the two rows. Repetition of an edge means parallel arrows.
    """
    # u,v,a,b,c.  The prescribed edges are a -> u and v -> b,c.
    # Bypassing u adds b -> c, and a -> c transmits the extra v -> a input.
    # Without that extra edge, v has only its prescribed outputs.
    f = (-1, 0, 1, 0, 0)
    g = (0, -1, 0, 1, 1)
    for copies, extra in product((1, 2), (False, True)):
        edges = [(2, 0), (1, 3), (1, 4), (3, 0)] + [(0, 4)] * copies
        if extra:
            edges.append((1, 2))
        yield 'extra input test', euler(5, edges), f, g, extra

    # u,v,z.  v overlaps, u is a sink with the extra input z. After
    # reflection the v -> z bundle determines if the deletion test succeeds.
    for multiplicity in (1, 2, 3):
        edges = [(1, 0), (2, 0)] + [(1, 2)] * multiplicity
        hit = multiplicity > 1
        event = 'reflected deletion test' if hit else 'pending dual'
        yield event, euler(3, edges), (-1, 1, 0), (0, -1, 1), hit

    # Removing u after reflection separates its new negative from v.
    edges = [(1, 0), (1, 3), (2, 0)]
    yield 'reflected cut vertex', euler(4, edges), (-1, 1, 0, 0), (0, -1, 0, 1), False

    # h is shared. The two incident bundles give dimension-one witnesses
    # at h from the injective and projective of the two small subquivers.
    for p, q in product((2, 3), repeat=2):
        edges = [(0, 1)] * p + [(1, 2)] * q
        yield 'glue shared positive', euler(3, edges), (0, 1, -q), (-p, 1, 0), True

    # u,v,a,b. A single a -> b joins the sides. A double prescribed bundle
    # with coefficient one activates its positive vertex on that side.
    for p, q in product((1, 2), repeat=2):
        edges = [(2, 0)] * p + [(1, 3)] * q + [(2, 3)]
        event = ('both active' if p == q == 2 else
                 'empty bundle' if p == q == 1 else 'one active')
        yield event, euler(4, edges), (-1, 0, 1, 0), (0, -1, 0, 1), p == q == 2

    # u,v,a,b. Each route from v to u goes through a positive vertex.
    # The additional edge a -> b joins the two marks after reflection.
    f = (-1, 0, 1, 0)
    g = (0, -1, 0, 1)
    diamond = [(1, 2), (2, 0), (1, 3), (3, 0)]
    yield 'common component', euler(4, diamond + [(2, 3)]), f, g, True
    yield 'rank-two join', euler(4, diamond + [(3, 0)]), f, g, True
    for leaf in ((2, 4), (4, 2), (3, 4), (4, 3)):
        yield 'proper tree path', euler(5, diamond + [leaf]), f + (0,), g + (0,), True

    # u,v,a,b,t,w. The arrows on a,b are prescribed, leaving marks t,w.
    f += (0, 0)
    g += (0, 0)
    base = [(2, 0), (1, 3), (4, 0), (1, 5)]
    yield 'missing side witness', euler(6, base + [(4, 3)]), f, g, False
    yield 'neutral connector', euler(6, base + [(2, 3)]), f, g, False
    for t_back, w_back in product((False, True), repeat=2):
        path = base + [(3, 4) if t_back else (4, 3), (5, 2) if w_back else (2, 5)]
        yield 'two paths', euler(6, path), f, g, False
        yield 'two paths', euler(6, path + [(2, 0)]), (-1, 0, 2, 0, 0, 0), g, t_back


def targeted(visits):
    counts = Counter()
    for event, matrix, f, g, expected in deep_cases():
        trace = check(matrix, f, g, expected, visits)
        assert event in trace, (event, trace, matrix, f, g)
        counts[event] += 1
    print('Targeted cases', sum(counts.values()), dict(sorted(counts.items())), 'OK')


def explicit_witnesses(visits):
    # The small-box comparison of seed 131 missed these three witnesses.
    examples = [
        ([(0, 1)] + [(0, 3)]*4 + [(1, 3), (2, 3)],
         (2, 1, 1, -1), (0, 0, -1, 0), (4, 0, 1, 16)),
        ([(0, 3)]*3 + [(1, 2)]*2 + [(1, 3)] + [(2, 3)]*7,
         (1, 0, 2, -2), (0, -1, -1, 1), (0, 9, 1, 7)),
        ([(0, 3)]*3 + [(1, 2)]*2 + [(2, 3)],
         (2, 0, 1, -1), (0, -1, 1, 0), (3, 2, 1, 9)),
    ]
    for edges, f, g, x in examples:
        assert dot(f, x) < 0 and dot(g, x) < 0
        assert dot(x, x) - sum(x[i]*x[j] for i, j in edges) == 1
        # A maximal minor of the differential survives modulo the prime.
        assert dim_end(x, edges, Random(143)) == 1
        check(euler(4, edges), f, g, True, visits)
        print('Witness', x, 'values', (dot(f, x), dot(g, x)), 'OK')


def main():
    visits = Counter()
    dynkin(visits)
    kronecker(visits)
    reflected(visits)
    targeted(visits)
    explicit_witnesses(visits)
    for matrix, f, g in [([[1, -19], [0, 1]], (3, -1), (-6, 3)),
                         ([[1, -1], [-1, 1]], (0, -1), (0, -1))]:
        try:
            decide(matrix, f, g)
        except ValueError:
            continue
        raise AssertionError('Expected input outside the domain')
    print('Dispatch', dict(sorted(visits.items())))
    print('OK')


if __name__ == '__main__':
    main()
