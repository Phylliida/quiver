"""Mixed minima in P11-REGULAR. Exact Euler, interval and cut checks."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _dot, _mv
from p11_schofield_check import calculate, combine, ma


def family(m, interior=False):
    # a --p--> b --q--> c <-- d. The interior test uses p=1, q=2.
    p, q = (1, 2) if interior else (m, 1)
    euler = [[1, -p, 0, 0], [0, 1, -q, 0], [0, 0, 1, 0], [0, 0, -1, 1]]
    k = (p*q, q, 1, 1)
    sequences = [((1, 0, 0, 0), (0, q, 1, 1), p*q, 1),
                 ((p, 1, 0, 0), (0, 0, 1, 1), q, 1),
                 ((0, 0, 0, 1), (p*q, q, 1, 0), 1, 1)]
    return euler, (-1, 0, 0, 0), (0, 0, 0, -1), k, sequences


def crossing(m):
    # a --> b --> c with an additional m arrows from a to c.
    euler = [[1, -1, -m], [0, 1, -1], [0, 0, 1]]
    k = (m+1, 1, 1)
    sequences = [((1, 0, 0), (0, 1, 1), m+1, 1),
                 ((1, 1, 0), (m, 0, 1), 1, 1)]
    return euler, (0, -1, 0), (-1, 1, 0), k, sequences


def pairing(form, u, v):
    return _dot(u, _mv(form, v))


def check_intervals(euler, f, g, k, sequences, chain, arrows):
    # The ordering is recovered from the sizes of the Schofield submodules.
    seq = [sequences[i] for i in chain]
    sub = [k] + [tuple(b*x for x in v) for u, v, a, b in seq] + [(0,)*len(k)]
    a = [None] + [s[2] for s in seq] + [1]
    b = [1] + [s[3] for s in seq] + [0]
    for i in range(1, len(chain)+1):
        for j in range(1, i):
            assert b[i] % b[j] == a[j] % a[i] == 0
            assert pairing(euler, seq[i-1][1], seq[j-1][1]) == b[i] // b[j]
            assert pairing(euler, seq[i-1][0], seq[j-1][0]) == a[j] // a[i]
            assert b[i]*pairing(euler, seq[j-1][1], seq[i-1][1]) == b[j]*(1-a[i]**2)
            count = b[i]*a[j] // (b[j]*a[i]) if j == i-1 else 0
            assert arrows[chain[j-1]][chain[i-1]] == count
    layers = []
    for i, upper in enumerate(sub[:-1]):
        for j in range(i+1, len(sub)):
            interval = combine(1, upper, -1, sub[j])
            weight = b[i]*a[j]
            assert min(interval) >= 0 and all(x % weight == 0 for x in interval)
            assert pairing(euler, interval, interval) == weight**2
            if j == i+1:
                layers.append(tuple(x // weight for x in interval))
    path = ma.identity(len(layers))
    for i in range(1, len(layers)):
        path[i-1][i] = -(a[i] // a[i+1]) * (b[i] // b[i-1])
    assert ma.mat_mul(ma.mat_mul(layers, euler), ma.transpose(layers)) == path
    assert _mv(layers, f) == (_dot(k, f) // a[1],) + (0,)*len(chain)
    assert _mv(layers, g) == (0,)*len(chain) + (_dot(k, g) // b[-2],)
    return len(layers)*(len(layers)+1)//2


def end_signs(euler, f, g, seq, chain, arrows, projectives, injectives, S, T):
    """Check the two projected classes and both expansions for each allowed split."""
    outside = sorted(set(range(len(seq))) - set(chain))
    first, last = seq[chain[0]][0], seq[chain[-1]][1]
    inverse = ma.int_inverse(euler)
    signs = []
    for mask in product((False, True), repeat=len(outside)):
        left = {h for h, bit in zip(outside, mask) if bit}
        right = set(outside) - left
        if any(arrows[i][j] and ((i in right and j not in right) or
                                 (j in left and i not in left))
               for i, j in product(range(len(seq)), repeat=2)):
            continue
        if any(_dot(f, injectives[h]) < 0 for h in left):
            continue
        if any(_dot(g, projectives[h]) < 0 for h in right):
            continue
        start, end = first, last
        for h in right:
            start = combine(1, start, -pairing(euler, projectives[h], first), S[h])
        for h in left:
            end = combine(1, end, -pairing(euler, last, injectives[h]), T[h])
        for root in (start, end):
            assert min(root) >= 0 or max(root) <= 0
            assert pairing(euler, root, root) == 1
        first_sum = tuple(-_dot(f, first)*x for x in start)
        last_sum = tuple(-_dot(g, last)*x for x in end)
        for h in outside:
            f_coeff = _dot(f, injectives[h]) if h in left else -_dot(f, projectives[h])
            g_coeff = _dot(g, projectives[h]) if h in right else -_dot(g, injectives[h])
            assert f_coeff >= int(h in right) and g_coeff >= int(h in left)
            first_sum = combine(1, first_sum, f_coeff, S[h])
            last_sum = combine(1, last_sum, g_coeff, T[h])
        assert first_sum == tuple(-x for x in _mv(inverse, f))
        assert last_sum == tuple(-x for x in _mv(ma.transpose(inverse), g))
        signs.append(''.join('+' if sum(root) > 0 else '-' for root in (start, end)))
    assert signs
    return signs


def check(euler, f, g, k, seq, *, sign_counts=None):
    projectives, injectives, T, delta = calculate(euler, f, g, k, seq)
    opposite = ma.transpose(euler)
    dual_seq = [(v, u, b, a) for u, v, a, b in seq]
    dual_B, dual_C, S, dual_delta = calculate(opposite, g, f, k, dual_seq)
    assert (dual_B, dual_C, dual_delta) == (injectives, projectives, delta)
    assert min(delta) < 0 < max(delta)
    size = len(seq)
    m = [-pairing(euler, u, v) for u, v, a, b in seq]
    simple_euler = ma.mat_mul(ma.mat_mul(T, euler), ma.transpose(T))
    assert ma.mat_mul(ma.mat_mul(S, euler), ma.transpose(S)) == simple_euler
    arrows = [[int(i == j) - simple_euler[i][j] for j in range(size)] for i in range(size)]
    assert min(map(min, arrows)) >= 0
    P = {i for i in range(size) if _dot(g, projectives[i]) < 0}
    Q = {i for i in range(size) if _dot(f, injectives[i]) < 0}
    chain = sorted(P & Q, key=lambda i: -seq[i][3]*sum(seq[i][1]))
    assert set(chain) == {i for i in range(size) if delta[i] < 0}
    for i, j in product(range(size), repeat=2):
        if arrows[i][j]:
            assert j not in P or i in P
            assert i not in Q or j in Q
        if _dot(g, T[i]) < 0 < _dot(g, T[j]):
            assert arrows[i][j] >= -_dot(g, T[i])*_dot(g, T[j])
        if _dot(f, S[i]) > 0 > _dot(f, S[j]):
            assert arrows[i][j] >= -_dot(f, S[i])*_dot(f, S[j])
    signs = end_signs(euler, f, g, seq, chain, arrows, projectives, injectives, S, T)
    if sign_counts is not None:
        sign_counts.update(signs)
    intervals = check_intervals(euler, f, g, k, seq, chain, arrows)
    inverse = ma.int_inverse(euler)
    minus_phi = ma.mat_mul(inverse, opposite)
    cuts = 0
    for mask in product((False, True), repeat=size):
        if any(arrows[i][j] and mask[j] and not mask[i]
               for i, j in product(range(size), repeat=2)):
            continue
        columns = [k] + [injectives[i] if mask[i] else projectives[i] for i in range(size)]
        left = tuple(ma.int_inverse(ma.mat_mul(euler, ma.transpose(columns)))[0])
        right = tuple(ma.transpose(ma.int_inverse(ma.mat_mul(columns, euler)))[0])
        assert right == _mv(minus_phi, left)
        for root in (left, right):
            assert min(root) >= 0 or max(root) <= 0
            assert pairing(euler, root, root) == 1
        expected_left = expected_right = k
        for i, added in enumerate(mask):
            if added:
                expected_left = combine(1, expected_left, -m[i], T[i])
            else:
                expected_right = combine(1, expected_right, -m[i], S[i])
        assert (left, right) == (expected_left, expected_right)
        cuts += 1
    # Remove all chain columns from the G expansion by telescoping their C rows.
    end = chain[-1]
    _, last, a, b = seq[end]
    residual = tuple(Fraction(x, b) for x in last)
    for h in set(range(size)) - set(chain):
        residual = combine(1, residual, -Fraction(_dot(g, projectives[h]), _dot(g, k)), T[h])
        for i in chain:
            residual = combine(1, residual, Fraction(arrows[h][i]*seq[i][2], seq[i][3]), injectives[h])
    assert residual == tuple(Fraction(x, _dot(g, k)) for x in _mv(ma.transpose(inverse), g))
    return cuts, intervals


if __name__ == '__main__':
    cases = [family(2, interior=True)]
    for multiplicity in (2, 3, 5, 2**20, 2**100):
        cases.extend([family(multiplicity), crossing(multiplicity)])
    total_cuts = total_intervals = 0
    sign_counts = Counter()
    for E, F, G, k, sequences in cases:
        reverse_sequences = [(v, u, b, a) for u, v, a, b in sequences]
        for data in ((E, F, G, k, sequences), (ma.transpose(E), G, F, k, reverse_sequences)):
            cuts, intervals = check(*data, sign_counts=sign_counts)
            total_cuts += cuts
            total_intervals += intervals
    print('mixed minima', 2*len(cases), 'cuts', total_cuts, 'intervals', total_intervals, 'OK')
    print('admissible splits', sum(sign_counts.values()), 'end signs', dict(sorted(sign_counts.items())))
