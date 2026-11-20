"""Checks for Lemma NZ (C' = CF, mu_k(B) = F^T B F) and the proof of Proposition seed orders
(embedding Q into Qhat = [[Q, wI], [-wI, 0]]) in writeup/simple-decidability.tex. Exact integers."""
import itertools, random, sys
sys.path.insert(0, '.')
from check_lemmas import mutate, seed_mutate, euler, coxeter, refl, connected
import numpy as np

def F_matrix(B, C, k):
    n = len(B)
    eps = 1 if any(C[i][k] > 0 for i in range(n)) else -1
    F = np.eye(n, dtype=int).astype(object)
    F[k][k] = -1
    for j in range(n):
        if j != k: F[k][j] = max(eps * B[k][j], 0)
    return F

random.seed(3)
nz_ok = order_ok = trials = 0
for _ in range(150):
    n = random.choice([2, 3, 4])
    Q = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = random.randint(0, 3); Q[i][j], Q[j][i] = b, -b
    A = np.array([[2 if i == j else -abs(Q[i][j]) for j in range(n)] for i in range(n)], dtype=object)
    w = 1
    while w * w <= 2 * max(sum(abs(x) for x in row) for row in A): w += 1
    N2 = 2 * n
    Qh = [[0] * N2 for _ in range(N2)]
    for i in range(n):
        for j in range(n): Qh[i][j] = Q[i][j]
        Qh[i][n + i], Qh[n + i][i] = w, -w
    Ah = np.array([[2 if i == j else -abs(Qh[i][j]) for j in range(N2)] for i in range(N2)], dtype=float)
    assert abs(np.linalg.det(Ah)) > 0.5
    seq = [random.randrange(n) for _ in range(random.randint(0, 7))]
    B, C = [r[:] for r in Q], [[int(i == j) for j in range(n)] for i in range(n)]
    Bh, Ch = [r[:] for r in Qh], [[int(i == j) for j in range(N2)] for i in range(N2)]
    ok_nz = True
    for k in seq:
        F = F_matrix(B, C, k)
        Cn = np.array(C, dtype=object).dot(F)
        Bn = F.T.dot(np.array(B, dtype=object)).dot(F)
        B2, C2 = seed_mutate(B, C, k)
        ok_nz &= (Cn == np.array(C2, dtype=object)).all() and (Bn == np.array(B2, dtype=object)).all()
        B, C = B2, C2
        Bh, Ch = seed_mutate(Bh, Ch, k)
    Cm = np.array(C, dtype=object)
    ok_nz &= (Cm.T.dot(np.array(Q, dtype=object)).dot(Cm) == np.array(B, dtype=object)).all()
    ok_nz &= abs(round(float(np.linalg.det(np.array(C, dtype=float))))) == 1
    nz_ok += ok_nz
    # old block and old c-vectors of the big seed
    assert all(Bh[i][j] == B[i][j] for i in range(n) for j in range(n))
    assert all(Ch[i][j] == (C[i][j] if i < n else 0) for i in range(N2) for j in range(n))
    # an ST order of the big seed, the induced order, and the three properties
    U0h = euler(Qh); Phih = coxeter(U0h); A2h = U0h + U0h.T
    xh = [tuple(Ch[i][a] for i in range(N2)) for a in range(N2)]
    U0 = euler(Q); Phi = coxeter(U0); A2 = U0 + U0.T
    found = False
    for perm in itertools.permutations(range(N2)):
        xs = [xh[a] for a in perm]
        pos = [min(v) >= 0 for v in xs]
        if pos != sorted(pos, reverse=True): continue
        P = np.eye(N2, dtype=int).astype(object)
        for v in xs: P = P.dot(refl(A2h, v))
        if not (P == Phih).all(): continue
        found = True
        L = np.array([[v[i] for v in xs] for i in range(N2)], dtype=object)
        G = L.T.dot(U0h).dot(L)
        unitri = all(G[a][a] == 1 for a in range(N2)) and all(G[a][b] == 0 for a in range(N2) for b in range(a))
        old = [a for a in perm if a < n]
        xo = [tuple(C[i][a] for i in range(n)) for a in old]
        Lo = np.array([[v[i] for v in xo] for i in range(n)], dtype=object)
        Go = Lo.T.dot(U0).dot(Lo)
        Uexp = np.array([[1 if a == b else (-B[old[a]][old[b]] if a < b else 0) for b in range(n)] for a in range(n)], dtype=object)
        P = np.eye(n, dtype=int).astype(object)
        for v in xo: P = P.dot(refl(A2, v))
        pos = [min(v) >= 0 for v in xo]
        order_ok += unitri and (Go == Uexp).all() and (P == Phi).all() and pos == sorted(pos, reverse=True)
        break
    assert found, "no ST order for Qhat"
    trials += 1
print(f"NZ (C'=CF, mu=F^T B F, B^t=C^TQC, det C=±1): {nz_ok}/{trials};  seed order via Qhat: {order_ok}/{trials}")
