"""Numerical check of the end-minor formula (RANK4.md §1a):
det G_{e-hat} / det A = 2[d2 + (d1-d2) X1(z_e)] for e = first, last position, along first-found runs."""
import sys
sys.argv = sys.argv[:1]
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0/pencil_tree.py').read().split("if __name__ == '__main__':")[0])
from mpmath import sqrt, mpf, matrix, det, eig
mp.dps = 50
for sd, sg in ((2, 1), (22, -1)):
    U = random_22(sd, sg); P = Pencil(U); n = 4
    Um = matrix(U); c = -mp.inverse(Um) * Um.T; A = Um + Um.T; detA = det(A)
    E, ER = eig(c); rho = P.rho
    T = c + mp.inverse(c)
    t1 = rho + 1/rho; t2 = [z for z in (E[k] + 1/E[k] for k in range(4)) if abs(z - t1) > 1e-10][0].real
    P1 = (T - t2*mp.eye(4)) / (t1 - t2); d1, d2 = 1/(2 - t1), 1/(2 - t2)
    x = mpf('0.7'); psi = [sqrt(x)*P.lp[k] + P.lm[k]/sqrt(x) for k in range(n)]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-q for q in v] if sum(v[k]*psi[k] for k in range(n)) < 0 else v for v in C]
    worst = 0
    for st in range(60):
        g = matrix([[sum(C[a][i]*(U[i][j]+U[j][i])*C[b][j] for i in range(n) for j in range(n)) for b in range(n)] for a in range(n)])
        for e in (0, 3):
            idx = [i for i in range(4) if i != e]
            minor = det(matrix([[g[a, b] for b in idx] for a in idx]))
            pz = P1 * matrix(C[e]); X1 = (pz.T * A * pz)[0] / 2
            worst = max(worst, abs(minor/detA - 2*(d2 + (d1 - d2)*X1)))
        r = P.step(C, x*(1-mpf(10)**-30), x*(1+mpf(10)**-30))
        if r[0] != 'move': break
        C = r[1]
    print('seed', sd, 'rho %.3f' % float(rho), 'states', st+1, 'max error', float(worst))
