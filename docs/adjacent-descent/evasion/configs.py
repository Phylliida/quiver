"""Count distinct block configurations along a run: key = (block Gram S_block in state order, minors
det[r_a, r_b]) where r(v) = (chi(d1,v), chi(d2,v)), d1, d2 an integral basis of rad A_G."""
import sys, ast
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
from iso_block import radical
U = ast.literal_eval(sys.argv[1]); k = int(sys.argv[2]); D = int(sys.argv[3]); cap = int(sys.argv[4])
n = len(U); G = [row[:k] for row in U[:k]]; R = radical(G)
psi, _ = core.psi_fixed(U, 'alg', D)
def chi(x, y): return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n) if x[i] and y[j])
d = [r + [0] * (n - k) for r in R]
keys = {}; firstseen = []
C = None; info = core.run(U, psi, D, cap=0, kblock=k)
for step in range(cap):
    Cc = info['C']; S = info['S']; ids = info['ident']
    bpos = [i for i in range(n) if ids[i] < k]
    rr = [(chi(d[0], Cc[i]), chi(d[1], Cc[i])) for i in bpos]
    Sb = tuple(tuple(S[i][j] for j in bpos) for i in bpos)
    mn = tuple(rr[a][0] * rr[b][1] - rr[a][1] * rr[b][0] for a in range(k) for b in range(a + 1, k))
    key = (Sb, mn, tuple(bpos))
    if key not in keys: keys[key] = step; firstseen.append(step)
    info = core.run(U, psi, D, cap=1, start=Cc, kblock=None)
    info['ident'] = ids  # block stays block (checked separately)
    if info['steps'] == 0: break
print('steps', step, 'distinct configs', len(keys), 'last new config at', firstseen[-1])
import collections
print('new configs per 500 steps:', collections.Counter(s // 500 for s in firstseen))
