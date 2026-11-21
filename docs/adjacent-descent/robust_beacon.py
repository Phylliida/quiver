"""Beacon as in the user's Sage code, computed robustly with mpmath eig (no failure on repeated
non-dominant eigenvalues): v+ / v- = left eigenvectors of c for the eigenvalues of largest / smallest
modulus, echelon-normalized (first nonzero entry 1), sign rule, psi = s v+ + v-/s."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf, eig, matrix as mpm

def beacon(U, s):
    n = len(U); c = [[-x for x in row] for row in S.mat_mul(S.inv_unitri(U), S.T(U))]
    E, ER = eig(mpm([[c[j][i] for j in range(n)] for i in range(n)]))   # eigen of c^T = left eigen of c
    idx = sorted(range(n), key=lambda k: abs(E[k]))
    kp, km = idx[-1], idx[0]
    if abs(abs(E[idx[-2]]) - abs(E[kp])) < mpf(10) ** (-mp.dps // 2): return None, 'tie'
    if abs(E[kp].imag) > mpf(10) ** (-mp.dps // 2): return None, 'complex'
    def norm(k):
        v = [ER[r, k].real for r in range(n)]
        f = next(x for x in v if abs(x) > mpf(10) ** (-mp.dps // 2))
        return [x / f for x in v]
    vp, vm = norm(kp), norm(km)
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = S.T(S.inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    if sum(w[i] * x[i] for i in range(n)) < 0: vm = [-t for t in vm]
    return [s * vp[k] + vm[k] / s for k in range(n)], None
