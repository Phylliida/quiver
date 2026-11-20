"""State of the user's descent after a given number of steps (exact integers, mpmath heights)."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf, nstr

def state(U, s, nsteps):
    n = len(U); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    bv, err = S.beacon(U, s)
    ht = lambda v: sum(v[k] * bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if ht(v) < 0 else v for v in C]
    for st in range(nsteps):
        for i, j in itertools.product(range(n), repeat=2):
            if i == j: continue
            a = sum(C[i][p] * A[p][q] * C[j][q] for p in range(n) for q in range(n))
            r = [C[i][k] - C[j][k] * a for k in range(n)]
            if abs(ht(r)) < ht(C[i]) * (1 - mpf(10) ** (-mp.dps + 20)):
                C[i] = [-t for t in r] if ht(r) < 0 else r
                break
        else:
            return C, A, bv, st
    return C, A, bv, nsteps

if __name__ == '__main__':
    mp.dps = 240
    B = [[0, 4, 2, 4, 3], [-4, 0, -1, -2, 3], [-2, 1, 0, -1, 2], [-4, 2, 1, 0, -6], [-3, -3, -2, 6, 0]]
    U = S.companion(B, list(range(5))); n = 5
    for cut in (20, 40, 100):
        C, A, bv, done = state(U, mpf('1.12'), cut)
        bil = lambda u, v: sum(u[p] * A[p][q] * v[q] for p in range(n) for q in range(n))
        print('after', done, 'steps: Gram =', [[bil(C[a], C[b]) for b in range(n)] for a in range(n)])
        print('   heights', [nstr(sum(v[k] * bv[k] for k in range(n)), 8) for v in C])
        print('   C =', C)
        d1 = [C[0][k] - C[1][k] for k in range(n)]; d2 = [C[0][k] - C[2][k] for k in range(n)]
        print('   d1', d1, 'd2', d2, 'A(d_i,d_j)', [bil(d1, d1), bil(d1, d2), bil(d2, d2)],
              'A(d,g0..g4)', [[bil(d, C[k]) for k in range(n)] for d in (d1, d2)])
        p1 = sum(d1[k] * bv[k] for k in range(n)); p2 = sum(d2[k] * bv[k] for k in range(n))
        print('   psi(d1)/psi(d2) =', nstr(p1 / p2, 30), flush=True)
