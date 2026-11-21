import sys, collections
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import ff
from mpmath import mp, mpf, sqrt
l = [-1, -1, 1, 1, 1, -1]
co = [[-2, 6, 5, -3, 3], [6, 6, -1, 1, -3], [-5, -1, -6, -4, 1], [6, 0, -1, -4, -3], [4, -3, 3, 3, -5], [3, 4, 5, 6, 1]]
k = 6
G = [[(1 if i == j else (2 * l[i] * l[j] if j > i else 0)) for j in range(k)] for i in range(k)]
dps = int(sys.argv[1]); N = int(sys.argv[2])
mp.dps = dps
r = [mpf(1), sqrt(2), sqrt(3), sqrt(5), sqrt(7)]
psi = [sum(c * x for c, x in zip(co[i], r)) for i in range(k)]
print('psi', [float(p) for p in psi])
tr = []
st, steps, C = ff.ff_run(G, None, dps, max_steps=N, psi=psi, trace=tr)
print(st, steps)
cnt = collections.Counter((m[0], m[1], m[2], m[3]) for m, h in tr)
print(cnt.most_common(20))
for i in list(range(0, 30)) + [100, 500, 1000, 2000, N - 3, N - 2, N - 1]:
    if i < len(tr): print(i, tr[i][0], [round(x, 7) for x in tr[i][1]], round(sum(tr[i][1]), 9))
print('final C', C)
