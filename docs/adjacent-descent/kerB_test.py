"""Candidate counterexamples for the first-found adjacent descent at EVERY s: a Markov triangle on
vertices 0,1,2 (weights 2, cyclic) and extra vertices i with B[i][0]+B[i][1]+B[i][2] = 0, so that
v = (1,1,1,0,...) lies in ker B = ker(c+1) and psi_s(v) = 0 for all s."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf
def mat(C, U): return [[sum(C[a][p]*U[p][q]*C[b][q] for p in range(len(U)) for q in range(len(U))) for b in range(len(U))] for a in range(len(U))]
def first_found(C, beacon, U):
    n = len(C); G = mat(C, U)
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    ht = lambda v: sum(v[k]*beacon[k] for k in range(n))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al*C[pivot][k] for k in range(n)]
            if abs(ht(r)) < ht(C[moved]) * (1 - mpf(10)**(-mp.dps//2)):
                v = [-x for x in r] if ht(r) < 0 else r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return rows
    return None
def run(U, s, cap):
    n = len(U); bv, err = S.beacon(U, s)
    if err: return err
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    for st in range(cap):
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall', st)
        C = nxt
    return ('cap', cap)
rng = random.Random(int(sys.argv[2])); n = int(sys.argv[1]); found = 0
for t in range(int(sys.argv[3])):
    B = [[0]*n for _ in range(n)]
    B[0][1], B[1][2], B[2][0] = 2, 2, 2
    for i in range(3, n):
        x, y = rng.randint(-4, 4), rng.randint(-4, 4); B[i][0], B[i][1], B[i][2] = x, y, -x - y
        for j in range(3, i): B[i][j] = rng.randint(-4, 4)
    for i in range(n):
        for j in range(n):
            if B[i][j] != 0: B[j][i] = -B[i][j]
    order = list(range(n))
    U = S.companion(B, order)
    res = {}
    for dps in (50, 100):
        mp.dps = dps
        res[dps] = [run(U, s, 3000) for s in (mpf(2)**(mpf(1)/(2*(n+1))), mpf('1.12'), mpf('0.77'))]
    if res[50] != res[100] or any(isinstance(r, tuple) and r[0] == 'cap' for r in res[50]):
        found += 1
        print('SUSPECT', B, 'dps50', res[50], 'dps100', res[100], flush=True)
print('done, suspects', found, flush=True)
