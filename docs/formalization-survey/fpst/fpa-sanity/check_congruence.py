"""Sanity check (not a proof) of the graded-mutation congruence E' = M^dagger E M (EULER-NOTE.md).

Random graded multiquivers (arrow-degree generating functions A_ij), loops allowed away from k,
2-cycles through k allowed (pre-mutation then creates loops, which E handles), random complementary
cancellations.  Checks M_out (row k = conj(A_kj), M_kk = -1) and M_in (row k = A_jk, M_kk = -t) for
the left mutation, and the right-mutation analogues.
"""
import random
import sympy as sp

t = sp.symbols('t')


def bar(p):
    return sp.expand(p.subs(t, 1 / t))


def euler(A, n):
    return sp.Matrix(n, n, lambda i, j: sp.expand((1 - t) * (1 if i == j else 0) - A[j, i] + t * bar(A[i, j])))


def premut(A, n, k, side):
    Ap = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            if i == k and j == k:
                Ap[i, j] = A[k, k]
            elif i == k:      # arrows k -> j: a* for a : j -> k
                Ap[i, j] = t * bar(A[j, k]) if side == 'L' else bar(A[j, k])
            elif j == k:      # arrows i -> k: b* for b : k -> i
                Ap[i, j] = bar(A[k, i]) if side == 'L' else t * bar(A[k, i])
            else:
                Ap[i, j] = sp.expand(A[i, j] + A[i, k] * A[k, j])
    return Ap


def rowmat(n, k, row, diag):
    M = sp.eye(n)
    for j in range(n):
        M[k, j] = diag if j == k else row[j]
    return M


def dag(M):
    return sp.Matrix(M.rows, M.cols, lambda i, j: bar(M[j, i]))


def rand_poly():
    return sum(t ** random.randint(-2, 2) for _ in range(random.randint(0, 2)))


random.seed(1)
for trial in range(60):
    n = random.randint(2, 5)
    k = random.randrange(n)
    A = sp.Matrix(n, n, lambda i, j: 0 if (i == k and j == k) else rand_poly())
    E = euler(A, n)
    for side in 'LR':
        Ap = premut(A, n, k, side)
        # random complementary cancellation T (T_ji = t * bar T_ij)
        T = sp.zeros(n, n)
        for _ in range(random.randint(0, 3)):
            i, j, r = random.randrange(n), random.randrange(n), random.randint(-2, 2)
            T[i, j] += t ** r
            T[j, i] += t ** (1 - r)
        Ep = euler(Ap - T, n)
        if side == 'L':
            Mout = rowmat(n, k, [bar(A[k, j]) for j in range(n)], -1)
            Min = rowmat(n, k, [A[j, k] for j in range(n)], -t)
        else:
            Mout = rowmat(n, k, [bar(A[k, j]) for j in range(n)], -1 / t)
            Min = rowmat(n, k, [A[j, k] for j in range(n)], -1)
        for M in (Mout, Min):
            D = (dag(M) * E * M - Ep).applyfunc(sp.expand)
            assert D == sp.zeros(n, n), (trial, side, D)
print("all congruence checks passed")
