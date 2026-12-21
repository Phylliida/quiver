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

sys.path.insert(0, str(here.parents[1] / 'dyadic-descent' / 'shorter'))
from integral import Stop, Sweeps, rounded


def _gram(form, columns):
    return ma.mat_mul(ma.transpose(columns), ma.mat_mul(form, columns))


def _integer_sweep(form, row):
    log = {}
    Sweeps(form, log, True).run(row)
    return log['P']


def _positive_heights(heights, basis, root):
    for column in zip(*basis):
        value = []
        for polynomial, coefficient in zip(heights, column):
            value = ma.padd(value, ma.pscale(polynomial, coefficient))
        if root.sign(value) <= 0:
            return False
    return True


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

    n = len(form)
    assert root.sign(entry(anchor, anchor)) > 0
    factors = [(entry(i, anchor), entry(anchor, i)) for i in range(n)]
    size = 2 + n + sum(map(abs, polynomial))
    size += sum(abs(z) for m in (form, ma.inv_unitri(form)) for row in m for z in row)
    limit = 8 * n * (2 * n + 6) * size.bit_length()
    # Try a small scale first.  A successful trial must also pass the exact
    # sign test in the recovered basis, independently of rounding precision.
    bits = 16
    while True:
        for j in range(n + 2):
            heights = [ma.padd(ma.pscale(a, n + 2), ma.pmul(b, [n + 2 - j, 0, j]))
                       for a, b in factors]
            row = rounded(heights, n + 2, 1 << bits, root)
            try:
                basis = _integer_sweep(form, row)
            except Stop:
                continue
            if _positive_heights(heights, basis, root):
                return basis
        if bits == limit:
            raise ArithmeticError('No certified hereditary section in the grid')
        bits = min(limit, 2 * bits)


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
    heights = [sum(col) for col in ma.transpose(signed)]
    assert all(min(col) >= 0 or max(col) <= 0 for col in ma.transpose(signed))
    basis = _integer_sweep(reduced, heights)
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
