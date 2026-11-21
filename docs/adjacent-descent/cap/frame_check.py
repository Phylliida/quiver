"""Exact sanity check of Steps 1-3 of CAP.md on mutation-acyclic examples (where the run ends obtuse,
so the final basis Gamma is the simple system Pi and theta = Gamma-coordinates is a frame, CAP §5).

For each example: replay the user's first-found adjacent descent (as in entry_growth.py: integer data,
heights in mpmath, Sage normalization, sign rule, s = 2^(1/(2(n+1)))), record every vector visited, then
check exactly (integer / rational arithmetic):
  * the final state is obtuse (G_ab <= 0 for a < b);
  * frame matrix M = Gamma^{-T} (column a = Gamma-coordinates of e_a), V = Gram(Gamma) = Gamma U Gamma^T:
    U = M^T V M  and  M^{-1} = U^{-1} M^T V   (Lemma 3, item 1);
  * every visited vector has nonnegative Gamma-coordinates k with sum(k) <= R = H0/h_min (Lemma 2);
  * every visited entry is <= R * G, G = max entry of Gamma (Lemma 3);
  * G <= sqrt(2 Theta) A^(n-1) R_fr (Lemma 3), and the total steps <= n(|visited per particle| - 1).
It also prints log10 of the actual R, G, R_fr next to the a priori bounds of cap/sizes.py.
Usage: python3 frame_check.py
"""
import itertools, math
from fractions import Fraction
from mpmath import mp, mpf
import entry_growth as eg
import sizes

def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]

def T(X): return [list(r) for r in zip(*X)]

def inv_exact(X):
    n = len(X); A = [[Fraction(v) for v in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(X)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [v / piv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]

def replay(U, maxsteps=100000):
    n = len(U); s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
    psi, rho = eg.beacon(U, s)
    ht = lambda v: sum(v[k] * psi[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if ht(v) < 0 else v for v in C]
    visited = [tuple(v) for v in C]; steps = 0
    for st in range(maxsteps):
        G = [[sum(C[a][p] * U[p][q] * C[b][q] for p in range(n) for q in range(n)) for b in range(n)] for a in range(n)]
        P = [[False] * n for _ in range(n)]
        for a in reversed(range(n)):
            for b in range(a + 1, n):
                P[a][b] = G[a][b] != 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b))
        found = None
        for a, b in itertools.combinations(range(n), 2):
            al = G[a][b]
            if al <= 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
            L = [r for r in range(a + 1, b) if P[r][b]]; R = [r for r in range(a + 1, b) if not P[r][b]]
            rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]; p = a + len(L)
            for mv, pv in ((b, a), (a, b)):
                r = [C[mv][k] - al * C[pv][k] for k in range(n)]
                if abs(ht(r)) < ht(C[mv]):
                    v = [-t for t in r] if ht(r) < 0 else r
                    if mv == b: rows[p], rows[p + 1] = v, C[a]
                    else: rows[p], rows[p + 1] = C[b], v
                    found = (rows, tuple(v)); break
            if found: break
        if not found: break
        C = found[0]; visited.append(found[1]); steps += 1
    return C, visited, steps, psi, ht

def check(name, U, beta):
    mp.dps = 60
    n = len(U)
    C, visited, steps, psi, ht = replay(U)
    Gram = matmul(matmul(C, U), T(C))
    obtuse = all(Gram[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
    M = T(inv_exact(C))                                   # column a = Gamma-coordinates of e_a
    assert all(v.denominator == 1 for r in M for v in r)
    M = [[int(v) for v in r] for r in M]
    V = Gram
    ok1 = matmul(matmul(T(M), V), M) == U
    Minv = inv_exact(M); rhs = matmul(matmul(inv_exact(U), T(M)), V)
    ok2 = Minv == rhs
    H0 = max(abs(ht([int(i == a) for i in range(n)])) for a in range(n))
    hmin = min(ht(g) for g in C)
    Rr = H0 / hmin
    Gmax = max(abs(x) for g in C for x in g)
    Rfr = max(sum(abs(M[v][a]) for v in range(n)) for a in range(n))
    Ci = inv_exact(C)                                     # x = k C  <=>  k = x C^{-1}
    worst_k = 0; ok3 = True
    for x in visited:
        k = [sum(Fraction(x[i]) * Ci[i][j] for i in range(n)) for j in range(n)]
        ok3 &= all(v.denominator == 1 and v >= 0 for v in k)
        worst_k = max(worst_k, int(sum(k)))
    maxent = max(abs(t) for x in visited for t in x)
    A = 1 + beta; Th = n * A ** n
    S = sizes.sizes(n, beta)
    print('%s: n=%d beta=%d, steps=%d, obtuse=%s' % (name, n, beta, steps, obtuse))
    print('  U = M^T V M: %s;  M^-1 = U^-1 M^T V: %s;  visited = N-combos of final basis: %s' % (ok1, ok2, ok3))
    print('  max sum k = %s <= R = H0/h_min = %s : %s' % (worst_k, mp.nstr(Rr, 8), worst_k <= Rr))
    print('  max entry visited = %d <= R*G = %s : %s' % (maxent, mp.nstr(Rr * Gmax, 8), maxent <= Rr * Gmax))
    print('  G = %d <= sqrt(2 Theta) A^(n-1) R_fr = %.4g : %s' % (Gmax, math.sqrt(2 * Th) * A ** (n - 1) * Rfr,
                                                               Gmax <= math.sqrt(2 * Th) * A ** (n - 1) * Rfr))
    print('  actual log10: R_fr %.2f, G %.2f, R %.2f, max entry %.2f;  a priori log10: R1 %.1f, G %.1f, R %.1f, E %.1f'
          % (math.log10(Rfr), math.log10(Gmax), float(mp.log10(Rr)), math.log10(maxent),
             S['R1'], S['G'], S['R'], S['E']))
    return obtuse and ok1 and ok2 and ok3

if __name__ == '__main__':
    good = True
    # writeup sec:example, small example: oriented triangle at sigma = (1,2,3)
    good &= check('triangle (11,-4,3)', [[1, -11, 4], [0, 1, -3], [0, 0, 1]], 11)
    # writeup sec:example, larger example at sigma = (1,3,2,4)
    good &= check('rank 4 example', [[1, -7, 0, 110], [0, 1, -5, 379], [0, 0, 1, -79], [0, 0, 0, 1]], 379)
    # prop:lowerbound family, k = 10: cyclic triangle b01 = 12, b12 = 2, b20 = 10, at sigma = (0,1,2)
    good &= check('triangle (12,2,10)', [[1, -12, 10], [0, 1, -2], [0, 0, 1]], 12)
    print('ALL CHECKS PASSED' if good else 'SOME CHECK FAILED')
