"""Exact checks for the simultaneous Schofield bound in P11-REGULAR.md.

The pendant diamond uses m-2 direct arrows. In the contracted basis
(0, 4, 3) the two Schofield sequences come from the two sink spaces.
The case m=3 gives the original three-vertex example.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_fixed import _dot, _mv
from p11_perp import ma


def combine(a, x, b, y):
    return tuple(a * i + b * j for i, j in zip(x, y))


def norm(matrix):
    return max(sum(map(abs, row)) for row in matrix)


def calculate(euler, left, right, k, sequences):
    def chi(x, y):
        return _dot(x, _mv(euler, y))

    A, B = -_dot(left, k), -_dot(right, k)
    assert A > 0 and B > 0 and chi(k, k) == 1
    projectives, injectives, deltas = [], [], []
    for U, V, a, b in sequences:
        m = -chi(U, V)
        assert chi(V, U) == 0 and chi(U, U) == chi(V, V) == 1
        assert m > 0 and a * a + b * b - m * a * b == 1
        assert combine(a, U, b, V) == k
        p, u = _dot(left, U), -_dot(right, U)
        v, q = -_dot(left, V), _dot(right, V)
        assert p >= 0 and q >= 0 and u > 0 and v > 0
        Bi = combine(m * a - b, U, a, V)
        Ci = combine(b, U, m * b - a, V)
        assert Ci == combine(m, k, -1, Bi)
        assert chi(k, Bi) == chi(Ci, k) == 0
        assert chi(Bi, k) == chi(k, Ci) == m
        assert chi(Bi, Bi) == chi(Ci, Ci) == 1
        delta = A * _dot(right, Bi) - B * _dot(left, Bi)
        assert delta == B * _dot(left, Ci) - A * _dot(right, Ci)
        assert delta == u * v - p * q > 0
        projectives.append(Bi)
        injectives.append(Ci)
        deltas.append(delta)

    # These rows are Euler-dual to k and the C_i, respectively.
    basis = ma.transpose([k, *injectives])
    dual = ma.int_inverse(ma.mat_mul(euler, basis))
    assert dual is not None
    simples = [tuple(row) for row in dual[1:]]
    first_dual = k
    for Ci, Ti in zip(injectives, simples):
        first_dual = combine(1, first_dual, -chi(k, Ci), Ti)
    assert tuple(dual[0]) == first_dual
    assert all(min(t) >= 0 and chi(t, k) == 0 for t in simples)
    assert [[chi(t, c) for c in injectives] for t in simples] == ma.identity(len(k) - 1)
    inverse = ma.int_inverse(euler)
    inverse_t = ma.transpose(inverse)
    for row in ma.identity(len(k)):
        rhs = tuple(_dot(row, k) * entry for entry in k)
        for Bi, Ti in zip(projectives, simples):
            rhs = combine(1, rhs, -_dot(row, Bi), Ti)
        assert rhs == _mv(inverse_t, row)
    assert _mv(inverse_t, combine(B, left, -A, right)) == _mv(ma.transpose(simples), deltas)
    return projectives, injectives, simples, deltas


def check(m):
    euler = [[1, -1, -m], [0, 1, 0], [0, 0, 1]]
    left, right = (1, -1, -1), (-1, 0, 1)
    k = (m, m, 1)
    sequences = [((1, 1, 0), (0, 0, 1), m, 1), ((m, 0, 1), (0, 1, 0), 1, m)]
    original = calculate(euler, left, right, k, sequences)
    projectives, injectives, simples, deltas = original
    assert simples == [(1, 1, 0), (1, 0, m)]
    assert deltas == [1, m - 1]

    # Here -F(k)=1 and -G(k)=m-1, so apply the bound in the opposite category.
    opposite = ma.transpose(euler)
    dual_sequences = [(V, U, b, a) for U, V, a, b in sequences]
    dual_B, dual_C, dual_T, dual_delta = calculate(opposite, right, left, k, dual_sequences)
    assert (dual_B, dual_C, dual_delta) == (injectives, projectives, deltas)
    assert dual_T == [(m * m - 1, 0, m), (0, 1, 0)]
    A, B = -_dot(right, k), -_dot(left, k)
    assert A == m - 1 >= B == 1
    inverse = ma.int_inverse(opposite)
    N = max(norm(inverse), norm(ma.transpose(inverse)))
    H = 2 * N * max(1, *map(abs, left + right))
    D = H * H * sum(sum(map(abs, row)) for row in opposite)
    bound = H * (1 + D) ** (len(k) - 1)
    assert N == m + 2 and D == H * H * (m + 4)
    active = [i for i, Bi in enumerate(dual_B) if _dot(left, Bi)]
    assert active == [1]
    assert all(deltas[i] >= A and max(dual_T[i]) <= H for i in active)

    # Solve the restricted Euler system independently of the known coefficients.
    T = [dual_T[i] for i in active]
    z = _mv(ma.transpose(inverse), tuple(-x for x in left))
    assert z == (m, 1, 1)
    gram = ma.mat_mul(ma.mat_mul(T, opposite), ma.transpose(T))
    rhs = _mv(T, _mv(opposite, z))
    coefficients = _mv(ma.int_inverse(gram), rhs)
    assert coefficients == tuple(_dot(left, dual_B[i]) for i in active)
    assert 1 + sum(map(abs, coefficients)) <= (1 + D) ** len(active)
    recovered = combine(1, z, -1, _mv(ma.transpose(T), coefficients))
    assert recovered == tuple(B * x for x in k)
    assert m == max(k) <= bound
    print(f'm={m} k={k} B_i={projectives} C_i={injectives}')
    print(f'  T_i={simples} dual T_i={dual_T} Delta={deltas} bound={bound} OK')


if __name__ == '__main__':
    for multiplicity in (3, 4, 5, 10, 64, 1024, 2**100):
        check(multiplicity)
