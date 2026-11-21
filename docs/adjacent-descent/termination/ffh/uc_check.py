"""Numerical first-found run on the orchestrator's U_c at the default s (eigenvectors via mpmath eig, Sage
normalization + sign rule), dps 60 and 120."""
import sys; sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import ff, tt, user_v2_sim as S
from mpmath import mp, mpf, eig, matrix
U = [[1,-2,2,4,-2],[0,1,-2,0,5],[0,0,1,-4,-3],[0,0,0,1,4],[0,0,0,0,1]]; n = 5
for d in (60, 120):
    mp.dps = d; c = tt.coxeter(U)
    E, ER = eig(matrix(c).T)               # right eigenvectors of c^T = left eigenvectors of c
    idx = sorted(range(n), key=lambda i: abs(E[i]))
    def vec(i):
        v = [ER[k, i] for k in range(n)]; f = next(x for x in v if abs(x) > mpf(10) ** (-d // 2))
        return [mp.re(x / f) for x in v]
    vp, vm = vec(idx[-1]), vec(idx[0])
    w = [vp[k] + vm[k] for k in range(n)]; UiT = S.T(S.inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    if sum(w[i] * x[i] for i in range(n)) < 0: vm = [-t for t in vm]
    s = ff.default_s(n); psi = [s * vp[k] + vm[k] / s for k in range(n)]
    r = ff.ff_run(U, None, d, 80000, psi=psi); C = r[2]
    print(d, r[0], r[1], 'rows 3,4 at the end:', C[3], C[4], 'heights0', [mp.nstr(abs(p), 6) for p in psi], flush=True)
