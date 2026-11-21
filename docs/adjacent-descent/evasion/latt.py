"""Integer kernel and Fincke-Pohst (copied from certify_tubular.py)."""
from fractions import Fraction
import math
def decided(b, what):
    assert b is True, what
    return True
def int_kernel(N, m):
    """Z-basis of {v in Z^m : N v = 0} (N list of integer rows), by unimodular column reduction."""
    rows = [list(r) for r in N]; T = [[int(i == j) for j in range(m)] for i in range(m)]
    col = 0
    for r in range(len(rows)):
        if col >= m: break
        while True:
            nz = [j for j in range(col, m) if rows[r][j] != 0]
            if not nz: break
            p = min(nz, key=lambda j: abs(rows[r][j]))
            for M_ in (rows, T):
                for row in M_: row[col], row[p] = row[p], row[col]
            done = True
            for j in range(col + 1, m):
                if rows[r][j] != 0:
                    q = rows[r][j] // rows[r][col]
                    for M_ in (rows, T):
                        for row in M_: row[j] -= q * row[col]
                    if rows[r][j] != 0: done = False
            if done: col += 1; break
    return [[T[i][j] for i in range(m)] for j in range(col, m)]

def fincke_pohst(Q, bound):
    """all nonzero integer x with x^T Q x <= bound (Q positive definite rational), exact."""
    m = len(Q); Qf = [[Fraction(Q[i][j]) for j in range(m)] for i in range(m)]
    # LDL^T
    Lm = [[Fraction(0)] * m for _ in range(m)]; Dg = [Fraction(0)] * m
    for i in range(m):
        Dg[i] = Qf[i][i] - sum(Lm[i][t] ** 2 * Dg[t] for t in range(i))
        decided(Dg[i] > 0, 'Fincke-Pohst: Q positive definite')
        Lm[i][i] = Fraction(1)
        for j in range(i + 1, m):
            Lm[j][i] = (Qf[j][i] - sum(Lm[j][t] * Lm[i][t] * Dg[t] for t in range(i))) / Dg[i]
    # x^T Q x = sum_i D_i (x_i + sum_{j>i} L_ji x_j)^2
    out = []
    x = [0] * m
    def rec(i, rem):
        if i < 0:
            if any(x): out.append(list(x))
            return
        c = sum(Lm[j][i] * x[j] for j in range(i + 1, m))
        # D_i (x_i + c)^2 <= rem
        import math
        r2 = rem / Dg[i]
        lo = math.floor(-c - math.isqrt(int(r2) + 1) - 2); hi = math.ceil(-c + math.isqrt(int(r2) + 1) + 2)
        for xi in range(lo, hi + 1):
            t = Dg[i] * (xi + c) ** 2
            if t <= rem:
                x[i] = xi; rec(i - 1, rem - t)
        x[i] = 0
    rec(m - 1, Fraction(bound))
    return out

