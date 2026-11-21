import sys, ast, collections
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import ff, tt
from mpmath import mp, mpf, nstr
U = ast.literal_eval(sys.argv[1]); s = sys.argv[2]; dps = int(sys.argv[3]); N = int(sys.argv[4])
mp.dps = dps
sv = None if s == 'alg' else ff.rat(s)
tr = []
st, k, C = ff.ff_run(U, sv, dps, max_steps=N, trace=tr)
print(st, k)
cnt = collections.Counter((m[0], m[1], m[2], m[3]) for m, h in tr)
print('moves (a,b,kind,alpha):', cnt.most_common(12))
for i in [0, 1, 2, 3, 10, 100, 1000, N//2, N-2, N-1]:
    if i < len(tr): print(i, tr[i][0], [round(x, 6) for x in tr[i][1]])
print('final C:', C)
n = len(U)
G = [[ff.chi(U, C[a], C[b]) for b in range(n)] for a in range(n)]
print('final G:', G)
