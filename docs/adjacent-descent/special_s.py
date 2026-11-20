"""Special s for a non-Lorentzian order: choose a hyperbolic w in W, its attracting isotropic
eigenvector f+, and s*^2 = -lam_-(f+)/lam_+(f+), so that psi_{s*}(f+) = 0. Then psi_{s*} is
bounded on the orbit w^k beta, so the height window contains infinitely many roots. Run the user's
descent at s* (high precision) and at nearby rational s, and count steps."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf, matrix as mpm, eig, sqrt
mp.dps = 80

def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def setup(B, order, word):
    U = S.companion(B, order); n = len(U)
    A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    def refl(i):  # matrix of s_{e_i}: x -> x - A(x, e_i) e_i
        return [[(1 if r == col else 0) - (A[col][i] if r == i else 0) for col in range(n)] for r in range(n)]
    w = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in word: w = mm(w, refl(i))
    E, ER = eig(mpm(w))
    k = max(range(n), key=lambda t: abs(E[t]))
    f = [ER[r, k].real for r in range(n)]
    return U, A, w, E[k], f

def lam_vectors(U):
    # recompute v_plus, v_minus as in the beacon (before scaling by s)
    b1, _ = S.beacon(U, mpf(1)); b2, _ = S.beacon(U, mpf(2))
    # b_s = s vp + vm/s  =>  solve for vp, vm
    n = len(U); vp = [(2 * b2[k] - b1[k]) / 3 for k in range(n)]; vm = [b1[k] - vp[k] for k in range(n)]
    return vp, vm

if __name__ == '__main__':
    a, b, c = map(int, sys.argv[1:4]); order = tuple(map(int, sys.argv[4].split(',')))
    word = [int(x) for x in sys.argv[5].split(',')]
    B = [[0, a, -c], [-a, 0, b], [c, -b, 0]]
    U, A, w, mu, f = setup(B, order, word)
    vp, vm = lam_vectors(U)
    lp = sum(vp[k] * f[k] for k in range(3)); lmv = sum(vm[k] * f[k] for k in range(3))
    s2 = -lmv / lp
    print('mu', mu, 'A(f,f)', sum(f[i] * A[i][j] * f[j] for i in range(3) for j in range(3)), 's*^2', s2)
    if s2 <= 0: print('no positive s*'); sys.exit()
    sstar = sqrt(s2)
    for label, s in [('s*', sstar)] + [('s*+1e-%d' % e, sstar + mpf(10) ** (-e)) for e in (2, 4, 6, 8, 10)]:
        r = S.user_run(U, s=s, max_steps=int(sys.argv[6]))
        print(label, float(s), r.get('error', 'halt'), len(r.get('steps', [])), flush=True)
