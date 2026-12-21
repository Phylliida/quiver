# Coordinator check (2026-12-20): Phi_path S_i = e S_{i+1} + (e^2-1) I_i on random weighted paths.
# Check Phi_path S_i = e_{i+1} S_{i+1} + (e_{i+1}^2 - 1) I_i on a path 0->1->...->t with e_j arrows (j-1 -> j),
# Phi = -E^{-1} E^T, E_ij = delta_ij - (#arrows i->j); I_i = column of path counts u -> i.
from fractions import Fraction
import random
def inv(M):
    n = len(M); A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]
rng = random.Random(3); bad = 0; tests = 0
for trial in range(300):
    t = rng.randint(1, 5); e = [None] + [rng.randint(1, 6) for _ in range(t)]
    n = t + 1
    E = [[int(i == j) - (e[j] if j == i + 1 else 0) for j in range(n)] for i in range(n)]
    Ei = inv(E); ET = [list(r) for r in zip(*E)]
    Phi = [[-sum(Ei[i][k] * ET[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    for i in range(t):
        col = [Phi[r][i] for r in range(n)]
        I = [0] * n
        for u in range(i + 1):
            p = 1
            for j in range(u + 1, i + 1): p *= e[j]
            I[u] = p
        exp = [e[i + 1] * int(r == i + 1) + (e[i + 1] ** 2 - 1) * I[r] for r in range(n)]
        tests += 1
        if col != exp: bad += 1
print('tests', tests, 'mismatches', bad)
