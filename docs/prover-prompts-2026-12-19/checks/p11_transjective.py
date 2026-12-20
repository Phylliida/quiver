"""P11. Forced comparisons for connected wild mutation-acyclic inputs.

Labels are zero-based. comparisons(B, order) gives a dictionary. Its verdict
is True (a seed order), False (a necessary condition fails), or None (the
regular comparisons need more information). In `forced`, (x, y) means
p[x] <= p[y] relative to the preprojective reference `reference`.
"""

from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import mutation_acyclic as ma


def _ordered_edges(B, orientation, signs):
    return frozenset((i, j) if signs[i] == signs[j] else (j, i)
                     for i, j in orientation)


@lru_cache(maxsize=128)
def _data(B):
    n = len(B)
    ma.check_skew(B)
    if not ma.is_connected(B):
        raise ValueError('Pass one connected component at a time')
    order = ma.winding_order(B)
    if order is None:
        raise ValueError('Expected the prescribed cyclic class')
    spectral = ma.ExactOrder(B, order, dominance=False)
    if spectral.type != 'wild':
        raise ValueError('Expected a wild component')
    orientation = ma.orientation(B, order)
    plus, minus = [[spectral.R.sign(x) for x in v]
                   for v in ma.perron_vectors(spectral)]
    if 0 in plus or 0 in minus:
        raise ValueError('Expected Perron lines with full support')
    transjective = frozenset(i for i in range(n) if plus[i] != minus[i])
    regular = frozenset(range(n)) - transjective
    reference_edges = _ordered_edges(B, orientation, minus)
    reference = ma.linear_extension(n, reference_edges)
    if reference is None:
        raise ValueError('Expected a preprojective reference order')
    U = ma.companion(B, reference)
    phi = ma.coxeter(U)
    values = ma.transpose(ma.inv_unitri(U))
    indices = [i for i in range(n) if reference[i] in transjective]
    forced = {(i, j) for i in regular for j in transjective}
    forced.update(reference_edges)
    # The (y, x) entry at step s is chi(Y, tau^s X).
    for s in range(n):
        for x in indices:
            for y in indices:
                if x != y and values[y][x] > 0:
                    forced.add((reference[x], reference[y]))
        if s + 1 < n:
            values = ma.mat_mul(phi, values)
    # A two-path with reference degree one gives its reverse comparison.
    for k in range(n):
        for i in range(n):
            if B[i][k] <= 0:
                continue
            for j in range(n):
                if B[k][j] > 0 and ((k, i) in reference_edges or (j, k) in reference_edges):
                    forced.add((j, i))
    return transjective, regular, reference, reference_edges, frozenset(forced)


def comparisons(B, order):
    """Test the proposed order and return the comparison data in vertex labels."""
    B = tuple(tuple(int(x) for x in row) for row in B)
    order = tuple(order)
    if sorted(order) != list(range(len(B))):
        raise ValueError('Expected a permutation of 0,...,n-1')
    transjective, regular, reference, edges, forced = _data(B)
    # On u before v in the reference a changed comparison has p[v]-p[u]=1.
    flip = ma.flip_potential(B, edges, ma.orientation(B, order))
    heights = None if flip is None else tuple(max(flip) - f for f in flip)
    if heights is None:
        verdict, reason = False, 'windings'
    elif max(heights) > 1:
        verdict, reason = False, 'spread'
    elif any(heights[i] > heights[j] for i, j in forced):
        verdict, reason = False, 'comparison'
    elif len({heights[i] for i in regular}) <= 1:
        verdict, reason = True, 'section'
    else:
        verdict, reason = None, 'regular'
    return dict(verdict=verdict, reason=reason, transjective=transjective,
                regular=regular, reference=reference, heights=heights, forced=forced)
