"""n = 8 tubular plantings with exactly two attaching vertices 6, 7 (independent radical directions)."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from iso_block import block_from, radical
vals = eval(sys.argv[1]); W = int(sys.argv[2]); k = 6
G = block_from(vals, k); R = radical(G); Gm = sympy.Matrix(G)
res = []
for a1, b1, a2, b2 in itertools.product(range(-W, W + 1), repeat=4):
    if a1 * b2 - a2 * b1 == 0: continue
    for y in range(-3, 4):
        X6 = Gm.T * sympy.Matrix([a1 * R[0][i] + b1 * R[1][i] for i in range(k)])
        X7 = Gm.T * sympy.Matrix([a2 * R[0][i] + b2 * R[1][i] for i in range(k)])
        U = [G[i] + [int(X6[i]), int(X7[i])] for i in range(k)] + [[0] * 6 + [1, y], [0] * 7 + [1]]
        out, v = core.ladder(U, 'alg', Ds=(60, 120), cap=2500, kblock=k)
        if not out or v == 'halt': continue
        if any(i['triple'] for _, i in out) or any(i['zero'] is not None and i['zero'] < 50 for _, i in out): continue
        fo = [i.get('first_out') for _, i in out]
        size = sum(abs(x) for r in U for x in r)
        print(size, v, (a1, b1, a2, b2, y), U, core.summarize(out, v), 'first_out', fo, flush=True)
