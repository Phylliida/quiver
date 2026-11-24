"""Isolated rank-3 block, first-found, random real functional psi that vanishes on an A-isotropic vector.
usage: python3 block3.py x y z trials seed"""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
from mpmath import mp, mpf, matrix, det
import ff

def iso_ok(psi, A):
    # restriction of A to ker psi indefinite <=> psi vanishes on an isotropic vector
    # basis of ker psi
    p = psi
    k1 = [p[1], -p[0], 0]; k2 = [p[2], 0, -p[0]]
    f = lambda u, v: sum(u[i]*A[i][j]*v[j] for i in range(3) for j in range(3))
    return f(k1,k1)*f(k2,k2) - f(k1,k2)**2 < 0

x, y, z, T, seed = map(int, sys.argv[1:6])
U = [[1, x, y], [0, 1, z], [0, 0, 1]]
A = [[U[i][j] + U[j][i] for j in range(3)] for i in range(3)]
rng = random.Random(seed)
stats = {}
for t in range(T):
    while True:
        q = [rng.gauss(0, 1) for _ in range(3)]
        if iso_ok(q, A): break
    res = []
    for dps in (30, 60):
        mp.dps = dps
        psi = [mpf(c) for c in q]
        out = ff.run([[1,0,0],[0,1,0],[0,0,1]], psi, U, cap=3000)
        res.append((out[0], out[1]))
    key = (res[0][0], res[0] == res[1])
    stats[key] = stats.get(key, 0) + 1
    if res[0] != res[1] or res[0][0] == 'cap':
        print('SUSPECT', q, res, flush=True)
    stats.setdefault('maxlen', 0); stats['maxlen'] = max(stats['maxlen'], res[1][1])
print((x, y, z), 'C =', x*x+y*y+z*z-x*y*z, stats)
