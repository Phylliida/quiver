"""T7: test 'Hom(P_i, tau^{-m} P_j) != 0 for all m >= d(i,j)' (graph distance in Q) for connected wild acyclic Q."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/descent/code')
import mutation_acyclic as M, dlib
def dist(B):
    n = len(B); D = [[0 if i == j else 99 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if B[i][j]: D[i][j] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n): D[i][j] = min(D[i][j], D[i][k] + D[k][j])
    return D
rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2]); worst = -99; viol = 0; tot = 0; hist = {}; wq = None
for t in range(T):
    n = rng.randint(3, 8); B = dlib.rand_acyclic(n, rng.choice([1, 2, 3]), rng)
    U = M.companion(B, list(range(n))); ci = M.coxeter_inverse(U)
    f, _ = M.fl_adjugate(M.coxeter(U))
    if len(M.strip_cyclotomic(f)) <= 1: continue   # finite type
    Ui = M.inv_unitri(U)
    P = [[Ui[a][j] for a in range(n)] for j in range(n)]   # [P_j] = column j of U^{-1}? check chi(P_j, e_k) = delta
    for j in range(n):
        if not all(sum(P[j][a] * U[a][k] for a in range(n)) == int(j == k) for k in range(n)):
            P[j] = [Ui[j][a] for a in range(n)]
    D = dist(B); tot += 1
    for j in range(n):
        v = P[j]; last0 = [-1] * n
        for m in range(0, 40):
            for i in range(n):
                if v[i] <= 0: last0[i] = m
            v = [sum(ci[a][b] * v[b] for b in range(n)) for a in range(n)]
        for i in range(n):
            st = last0[i] + 1   # coordinate i positive for all m >= st (checked up to 39)
            hist[st - D[i][j]] = hist.get(st - D[i][j], 0) + 1
            if st - D[i][j] > worst: worst = st - D[i][j]; wq = (M.upper(B), i, j, D[i][j], st)
print('quivers', tot, 'hist of (stable-start - d)', sorted(hist.items()), 'worst', wq)
