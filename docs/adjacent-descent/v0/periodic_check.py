import sys, itertools
from mpmath import mp, mpf, sqrt, matrix
mp.dps = 300
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
import ff
U = [[1, 2, 2], [0, 1, -2], [0, 0, 1]]
A = [[U[i][j]+U[j][i] for j in range(3)] for i in range(3)]
phi = (1 + sqrt(5))/2
for psi in ([-1, phi - 1, -(2 - phi)], [1, -(phi - 1), (2 - phi)]):
    psi = [mpf(x) for x in psi]
    Am = matrix(A); Q = (matrix([psi]) * Am**-1 * matrix(psi))[0]
    print('psi', [mp.nstr(x, 8) for x in psi], ' Q*(psi) =', mp.nstr(Q, 5), ' psi(1,1,-1) =', mp.nstr(psi[0]+psi[1]-psi[2], 5))
    ht = lambda v: sum(v[k]*psi[k] for k in range(3))
    C = [[(1 if ht([int(i==j) for j in range(3)]) > 0 else -1)*int(i == j) for j in range(3)] for i in range(3)]
    Af = lambda x, y: sum(x[p]*A[p][q]*y[q] for p in range(3) for q in range(3))
    fires = None; seq = []
    for st in range(400):
        G = [[Af(C[i], C[j]) for j in range(3)] for i in range(3)]; h = [ht(c) for c in C]
        pair = any(h[i]**2 + h[j]**2 - G[i][j]*h[i]*h[j] <= 0 for i in range(3) for j in range(i+1, 3))
        zs = []
        for i in range(3):
            for j in range(i+1, 3):
                if G[i][j] <= -2: zs.append([C[i][k]+C[j][k] for k in range(3)])
                elif G[i][j] == 2:
                    d = [C[i][k]-C[j][k] for k in range(3)]; zs.append(d if ht(d) > 0 else [-t for t in d])
        icc = any(Af(zs[a], zs[b]) > 0 for a in range(len(zs)) for b in range(a+1, len(zs)))
        if (pair or icc) and fires is None: fires = (st, 'pair' if pair else 'icc')
        nxt = ff.first_found(C, psi, U)
        if nxt is None: print('  halted at', st); break
        C = nxt if not isinstance(nxt, tuple) else nxt[0]
        seq.append(tuple(sorted(G[i][j] for i in range(3) for j in range(i+1,3))))
    print('  steps run', st+1, ' rule firing:', fires, ' min height', mp.nstr(min(ht(c) for c in C), 5), ' max entry', max(abs(x) for r in C for x in r), ' distinct Grams', len(set(seq)))
