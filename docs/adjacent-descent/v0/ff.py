"""Minimal exact first-found simulator (user's descend_adjacent) on an arbitrary lattice.

State: list of integer vectors C (rows) in Z^k, with chi(x,y) = x^T U y (U upper unitriangular integer).
psi: list of mpf (any real functional).  Heights psi(C[i]) > 0.
Ties |h_new| = h_old up to relative 10^(-dps/2) count as inadmissible (as kerB_test.first_found).
"""
import itertools
from mpmath import mp, mpf


def chi(x, y, U):
    k = len(U)
    return sum(x[i] * U[i][j] * y[j] for i in range(k) for j in range(k) if U[i][j])


def gram(C, U):
    n = len(C)
    return [[chi(C[a], C[b], U) for b in range(n)] for a in range(n)]


def ht(v, psi):
    return sum(v[k] * psi[k] for k in range(len(v)) if v[k])


def first_found(C, psi, U, G=None, info=False):
    n = len(C)
    if G is None: G = gram(C, U)
    prec = [[False] * n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a + 1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a + 1, b))
    tol = 1 - mpf(10) ** (-(mp.dps // 2))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a + 1, b)): continue
        L = [r for r in range(a + 1, b) if prec[r][b]]; R = [r for r in range(a + 1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al * C[pivot][k] for k in range(len(C[0]))]
            hr = ht(r, psi)
            if abs(hr) < ht(C[moved], psi) * tol:
                v = [-x for x in r] if hr < 0 else r
                rows[p], rows[p + 1] = (v, C[a]) if moved == b else (C[b], v)
                if info: return rows, (a, b, 'sigma' if moved == b else 'sigma^-1', al)
                return rows
    return None


def run(C, psi, U, cap=10000, trace=False):
    C = [[-x for x in v] if ht(v, psi) < 0 else list(v) for v in C]
    tr = []
    for st in range(cap):
        out = first_found(C, psi, U, info=True)
        if out is None:
            G = gram(C, U); n = len(C)
            ob = all(G[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
            return ('obtuse' if ob else 'stall', st, C, tr)
        C, mv = out
        if trace: tr.append(mv)
    return ('cap', cap, C, tr)
