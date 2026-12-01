"""Check the prover's engineered hidden form (improved-gadget-3.txt ~14100): the sweep DABC has a 2-dim (-1)-eigenspace
iff Pf = c_DA c_BC - c_DB c_AC + c_DC c_AB = 0; char poly of S_w and S_{w^2}; selector (0,-1480,77,3) with q S_w = -q;
and the identity 2 det(S - I) = 4 - 4 tr S + (tr S)^2 - tr S^2 for 4x4 reciprocal char polys."""
from fractions import Fraction as Fr
import random
def mat_mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def refl(H, i):
    n = len(H); S = [[int(r == c) for c in range(n)] for r in range(n)]
    for c in range(n): S[i][c] -= H[i][c]
    return S
def det(M):
    M = [[Fr(x) for x in r] for r in M]; n = len(M); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c+1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n): M[r][k] -= f * M[c][k]
    return d
def charpoly_at(M, lam): n = len(M); return det([[M[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)])
def rank(M):
    M = [[Fr(x) for x in r] for r in M]; n, m = len(M), len(M[0]); rk = 0
    for c in range(m):
        p = next((r for r in range(rk, n) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(n):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]; M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk
A, B, C, D = 0, 1, 2, 3
H = [[2,-24,-30,-18],[-24,2,-18,-30],[-30,-18,2,-24],[-18,-30,-24,2]]
# row-covector action q -> q S_i, chronological word D A B C: S_w = S_D S_A S_B S_C acting on row vectors
Sw = mat_mul(mat_mul(mat_mul(refl(H, D), refl(H, A)), refl(H, B)), refl(H, C))
I4 = [[int(i == j) for j in range(4)] for i in range(4)]
print("dim ker(S_w + I) =", 4 - rank([[Sw[i][j] + I4[i][j] for j in range(4)] for i in range(4)]))
# char poly check: (l+1)^2 (l^2 - 242062 l + 1) at several points
ok = all(charpoly_at(Sw, Fr(l)) == (l+1)**2 * (l*l - 242062*l + 1) for l in range(-3, 4))
print("char poly S_w = (l+1)^2 (l^2 - 242062 l + 1):", ok)
Su = mat_mul(Sw, Sw)
ok = all(charpoly_at(Su, Fr(l)) == (l-1)**2 * (l*l - 58594011842*l + 1) for l in range(-3, 4))
print("char poly S_{w^2} = (l-1)^2 (l^2 - 58594011842 l + 1):", ok)
q = [0, -1480, 77, 3]
qS = [sum(q[k]*Sw[k][j] for k in range(4)) for j in range(4)]
print("q S_w == -q:", qS == [-x for x in q])
# Pfaffian criterion on random symmetric even weights (order D, A, B, C)
agree = 0; trials = 0
for _ in range(400):
    c = {}
    for i in range(4):
        for j in range(i+1, 4): c[(i, j)] = c[(j, i)] = 2*random.randint(1, 30)
    if random.random() < 0.5:   # force Pf = 0 sometimes: c_DB c_AC = c_DA c_BC + c_DC c_AB
        num = c[(D,A)]*c[(B,C)] + c[(D,C)]*c[(A,B)]
        if num % c[(A,C)] == 0: c[(D,B)] = c[(B,D)] = num // c[(A,C)]
    Hh = [[2 if i == j else -c[(i, j)] for j in range(4)] for i in range(4)]
    S = mat_mul(mat_mul(mat_mul(refl(Hh, D), refl(Hh, A)), refl(Hh, B)), refl(Hh, C))
    pf = c[(D,A)]*c[(B,C)] - c[(D,B)]*c[(A,C)] + c[(D,C)]*c[(A,B)]
    has = det([[S[i][j] + I4[i][j] for j in range(4)] for i in range(4)]) == 0
    trials += 1; agree += (has == (pf == 0))
    tr = sum(S[i][i] for i in range(4)); S2 = mat_mul(S, S); tr2 = sum(S2[i][i] for i in range(4))
    assert 2*det([[S[i][j] - I4[i][j] for j in range(4)] for i in range(4)]) == 4 - 4*tr + tr*tr - tr2
print(f"Pfaffian criterion agrees in {agree}/{trials} random cases; 2det(S-I) trace identity holds in all")
