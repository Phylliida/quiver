"""Exact checks of the prover's counterexample to (ESC) (prover-prompt-esc-response.txt)."""
from fractions import Fraction as Fr
from itertools import product
def mutate(M, k, n):
    R = [row[:] for row in M]
    for i in range(len(M)):
        for j in range(n):
            if i == k or j == k: R[i][j] = -M[i][j]
            else: R[i][j] = M[i][j] + (abs(M[i][k]) * M[k][j] + M[i][k] * abs(M[k][j])) // 2
    return R
V = [(P, i, s, e) for P in "LR" for i in (1, 2) for s in (1, -1) for e in (1, -1)]
idx = {x: t for t, x in enumerate(V)}; n = len(V)
H = {(1, 1): 8, (1, -1): 4, (-1, 1): 4, (-1, -1): 8}
def Esite(i, s, j, t):
    if i == j: return 0
    return H[(s, t)] if (i, j) == (1, 2) else -H[(t, s)]
def build(X, D=None):
    B = [[0] * n for _ in range(n)]
    for (P, i, s, e) in V:
        for (Q, j, t, f) in V:
            a, b = idx[(P, i, s, e)], idx[(Q, j, t, f)]
            if P == Q:
                d = 1 if D is None else D[P][(i, s)] * D[P][(j, t)]
                B[a][b] = e * f * d * Esite(i, s, j, t)
            elif P == "L":
                B[a][b] = s * t * X[i - 1][j - 1]
            else:
                B[a][b] = -(t * s * X[j - 1][i - 1])
    return B
X0 = [[4, 0], [0, 4]]
B0 = build(X0)
assert all(B0[a][b] == -B0[b][a] for a in range(n) for b in range(n))
ones = [1] * n
print("all-ones in kernel:", all(sum(B0[a][b] for b in range(n)) == 0 for a in range(n)))
print("budgets at source:", sorted({sum(max(B0[b][a], 0) for b in range(n)) for a in range(n)}))
print("entries = 0 mod 4:", all(x % 4 == 0 for r in B0 for x in r))
def rank(M):
    M = [[Fr(x) for x in r] for r in M]; rk = 0; rows, cols = len(M), len(M[0])
    for c in range(cols):
        p = next((r for r in range(rk, rows) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(rows):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]; M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk
print("corank at source:", n - rank(B0))
def read_checkpoint(B):
    """Return (X, D) if B has checkpoint form, else None."""
    X = [[B[idx[("L", i, 1, 1)]][idx[("R", j, 1, 1)]] for j in (1, 2)] for i in (1, 2)]
    D = {}
    for P in "LR":
        # signs: D[P][(i,s)] relative to site (1,1)
        ref = B[idx[(P, 1, 1, 1)]][idx[(P, 2, 1, 1)]]  # = D11 D21 * 8
        D[P] = {}
        D[P][(1, 1)] = 1
        for (j, t) in [(2, 1), (2, -1)]:
            D[P][(j, t)] = B[idx[(P, 1, 1, 1)]][idx[(P, j, t, 1)]] // Esite(1, 1, j, t)
        D[P][(1, -1)] = B[idx[(P, 1, -1, 1)]][idx[(P, 2, 1, 1)]] // Esite(1, -1, 2, 1) * D[P][(2, 1)]
    if any(abs(d) != 1 for P in "LR" for d in D[P].values()): return None
    return (X, D) if build(X, D) == B else None
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def T(A): return [[A[j][i] for j in range(2)] for i in range(2)]
R = {1: [[-1, 0], [4, 1]], 2: [[1, 4], [0, -1]]}
a = [s if P == "L" else 0 for (P, i, s, e) in V]
M = [r[:] for r in B0] + [a[:], [-x for x in a]]
Xpred = X0; ok_cp = ok_X = ok_neg = True; letters = [("L", 1), ("L", 2), ("R", 1), ("R", 2)] * 3
v = ones[:]; asc = True
for (P, i) in letters:
    for (s, e) in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        k = idx[(P, i, s, e)]
        Bc = M[:n]; bud = sum(max(Bc[b][k], 0) * v[b] for b in range(n))
        asc &= bud > 2 * v[k]; v[k] = -v[k] + bud
        M = mutate(M, k, n)
    cp = read_checkpoint(M[:n])
    ok_cp &= cp is not None
    Xpred = mm(R[i], Xpred) if P == "L" else mm(Xpred, T(R[i]))
    ok_X &= cp is not None and cp[0] == Xpred
    ok_neg &= M[n] == [-x for x in M[n + 1]] and any(M[n])
print("every block endpoint is a checkpoint:", ok_cp)
print("coupling follows X -> R_i X / X R_i^T:", ok_X)
print("frozen rows a, -a negatives and nonzero at every block endpoint:", ok_neg)
print("every single mutation of 3 periods is a strict ascent of v = 1:", asc)
C = mm(R[2], R[1]); CN = [[1, 0], [0, 1]]; CTN = [[1, 0], [0, 1]]
for _ in range(3): CN = mm(C, CN); CTN = mm(CTN, T(C))
print("X after 3 periods == 4 C^3 (C^T)^3:", Xpred == [[4 * x for x in r] for r in mm(CN, CTN)], " trace C =", C[0][0] + C[1][1])
cp = read_checkpoint(M[:n]); print("corank at the 3-period checkpoint:", n - rank(M[:n]))

# GN Remark 2.4(3): do all principal C-matrix entries grow along the walk?
Mp = [r[:] for r in B0] + [[int(u == j) for j in range(n)] for u in range(n)]
mins = []
for t, (P, i) in enumerate([("L", 1), ("L", 2), ("R", 1), ("R", 2)] * 4):
    for (s, e) in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        Mp = mutate(Mp, idx[(P, i, s, e)], n)
    if t % 4 == 3:
        Cm = Mp[n:]; mins.append((sum(1 for r in Cm for x in r if x == 0), min(abs(x) for r in Cm for x in r)))
print("principal C-matrix after each period: (number of zero entries, min |entry|):", mins)
