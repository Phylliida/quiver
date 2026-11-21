"""Single-attachment tubular plantings: block G at 0..5, vertex 6 attached via x = G^T(a d1 + b d2),
further outside vertices 7.. attached only among {6, 7, ...} (entries in [-Y, Y]); block columns of
7.. are zero, so block-(7..) pairs have G = 0 forever."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from iso_block import block_from, radical
fn, n, W, Y, ntr, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
rng = random.Random(seed)
lines = [l for l in open(fn)]
tally = {}
for t in range(ntr):
    line = rng.choice(lines)
    vals = eval(line.split('G ')[1].split(' per')[0]); k = 6
    G = block_from(vals, k); R = radical(G); Gm = sympy.Matrix(G)
    a, b = rng.randint(-W, W), rng.randint(-W, W)
    if (a, b) == (0, 0): continue
    x = Gm.T * sympy.Matrix([a * R[0][i] + b * R[1][i] for i in range(k)])
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(k):
        for j in range(k): U[i][j] = G[i][j]
        U[i][6] = int(x[i])
    for i in range(6, n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-Y, Y)
    out, v = core.ladder(U, 'alg', Ds=(60, 120), cap=3000, kblock=k)
    if not out: tally['noeig'] = tally.get('noeig', 0) + 1; continue
    trip = any(i['triple'] for _, i in out); z0 = any(i['zero'] == 0 for _, i in out)
    fo = [i.get('first_out') for _, i in out]
    key = '%s/%s%s' % (v, 'tri' if trip else 'notri', '/Z0' if z0 else '')
    tally[key] = tally.get(key, 0) + 1
    if v != 'halt' and not z0:
        print(key, U, core.summarize(out, v), 'first_out', fo, flush=True)
print('SUMMARY', tally, flush=True)
