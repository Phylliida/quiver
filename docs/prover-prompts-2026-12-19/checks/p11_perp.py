"""Compute a hereditary presentation of the left perpendicular to a regular X.

Use perpendicular(B, x) on a connected wild mutation-acyclic matrix. Labels
are zero based. The columns of 'simples' are the simple dimension vectors
of the perpendicular in a recovered ambient hereditary presentation.
"""

from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from p11_transjective import _data, ma

sys.path.insert(0, str(here.parents[1] / 'dyadic-descent' / 'manuscript' / 'v6.1'))
from plane import OnWall


def _gram(form, columns):
    return ma.mat_mul(ma.transpose(columns), ma.mat_mul(form, columns))


def _ambient_frame(form, anchor):
    """Return the simple basis in the given exceptional sequence coordinates."""
    polynomial, adjugate = ma.fl_adjugate(ma.coxeter(form))
    root = ma.ExactOrder._spectral(polynomial, dominance=False)
    if isinstance(root, str):
        raise ValueError('Expected a wild ambient frame')
    adjugate.reverse()

    def entry(i, j):
        return root.reduce([-sum(row[t][i] * form[t][j] for t in range(j + 1))
                            for row in adjugate])

    # The regular anchor has positive diagonal in the rank-one matrix K.
    assert root.sign(entry(anchor, anchor)) > 0
    heights = [ma.padd(entry(i, anchor), entry(anchor, i)) for i in range(len(form))]
    log = {'comparisons': 0}
    sweep = OnWall(form, log, True)
    sweep.run(heights, root.sign, max(map(abs, ma.upper(form))))
    return log['P']


class _PositiveSweep(OnWall):
    """Use ordinary integer heights and allow a disconnected output."""

    def finish(self):
        basis = ma.transpose([self.X[i] for i in self.order])
        euler = _gram(self.U, basis)
        assert all(x == int(i == j) if i >= j else x <= 0
                   for i, row in enumerate(euler) for j, x in enumerate(row))
        return basis


def perpendicular(B, x, *, ambient_basis=None):
    """Return the Euler forms, simple classes, row f and projected classes.

    For checking a specified root, ambient_basis may supply its simple
    basis in the reverse reference order of the summand classes.
    """
    B = tuple(tuple(map(int, row)) for row in B)
    _, regular, order, _, _ = _data(B)
    if x not in regular:
        raise ValueError('The distinguished variable must be regular')
    labels = list(reversed(order))
    k = labels.index(x)
    n = len(labels)
    # T_i are the summand classes in reverse reference order.
    inverse = ma.inv_unitri(ma.companion(B, order))
    form = [row[::-1] for row in ma.transpose(inverse)[::-1]]
    if ambient_basis is None:
        ambient_basis = _ambient_frame(form, k)
    ambient = _gram(form, ambient_basis)
    classes = ma.int_inverse(ambient_basis)
    assert classes is not None
    assert all(row[labels.index(j)] >= 0 for j in regular for row in classes)
    remaining = [i for i in range(n) if i != k]
    projection = [[int(i == j) - (form[j][k] if i == k else 0)
                   for j in remaining] for i in range(n)]
    reduced = _gram(form, projection)
    signed = ma.mat_mul(classes, projection)
    heights = [[sum(col)] for col in ma.transpose(signed)]
    assert all(h[0] for h in heights)
    assert all(min(col) >= 0 or max(col) <= 0 for col in ma.transpose(signed))
    # Even for very small reduced entries the initial ambient heights
    # may be large. Include their bit lengths in the safety cap.
    cap = max(max(map(abs, row)) for row in reduced + signed)
    basis = _PositiveSweep(reduced, {'comparisons': 0}, False).run(
        heights, lambda p: (p[0] > 0) - (p[0] < 0), cap)
    simples = ma.mat_mul(signed, basis)
    assert min(map(min, simples)) >= 0
    euler = _gram(ambient, simples)
    assert euler == _gram(reduced, basis)
    functional = ma.mat_mul([form[k]], ma.mat_mul(projection, basis))[0]
    projected = ma.transpose(ma.int_inverse(basis))
    others = [labels[i] for i in remaining]
    return dict(ambient=ambient, euler=euler, simples=simples, f=functional,
                classes=dict(zip(labels, ma.transpose(classes))),
                projected=dict(zip(others, projected)))
