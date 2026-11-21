"""Minimal tubular plantings: U = [[G, x],[0, 1]] (n = 7), x = G^T (a d1 + b d2), |a|,|b| <= W."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from iso_block import block_from, radical
W = int(sys.argv[1]); fn = sys.argv[2]
for line in open(fn):
    vals = eval(line.split('G ')[1].split(' per')[0]); k = 6
    G = block_from(vals, k); R = radical(G); Gm = sympy.Matrix(G)
    for a, b in itertools.product(range(-W, W + 1), repeat=2):
        if (a, b) == (0, 0): continue
        x = Gm.T * sympy.Matrix([a * R[0][i] + b * R[1][i] for i in range(k)])
        U = [G[i] + [int(x[i])] for i in range(k)] + [[0] * k + [1]]
        out, v = core.ladder(U, 'alg', Ds=(60, 120), cap=3000, kblock=k)
        if not out: continue
        trip = any(i['triple'] for _, i in out)
        fo = [i.get('first_out') for _, i in out]
        print('%s/%s' % (v, 'tri' if trip else 'notri'), 'a,b=', (a, b), U, core.summarize(out, v), 'first_out', fo, flush=True)
