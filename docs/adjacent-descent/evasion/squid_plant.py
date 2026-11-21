"""Plant a tubular squid block (weights w) at the front of U with two attached outside vertices
(columns G^T delta, delta in rad) and one outside entry y; run the user's descent at the algebraic s."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from iso_block import radical
w = eval(sys.argv[1]); W = int(sys.argv[2]); maxprint = int(sys.argv[3]) if len(sys.argv) > 3 else 5
k = 2 + sum(p - 1 for p in w)
G = [[int(i == j) for j in range(k)] for i in range(k)]
G[0][1] = -2; pos = 2
for p in w:
    G[0][pos] = -1; G[1][pos] = 1
    for t in range(p - 2): G[pos + t][pos + t + 1] = -1
    pos += p - 1
R = radical(G); Gm = sympy.Matrix(G); found = 0
for a1, b1, a2, b2 in itertools.product(range(-W, W + 1), repeat=4):
    if a1 * b2 - a2 * b1 == 0: continue
    for y in (-3, 3, -2, 2, -1, 1):
        X1 = Gm.T * sympy.Matrix([a1 * R[0][i] + b1 * R[1][i] for i in range(k)])
        X2 = Gm.T * sympy.Matrix([a2 * R[0][i] + b2 * R[1][i] for i in range(k)])
        U = [G[i] + [int(X1[i]), int(X2[i])] for i in range(k)] + [[0] * k + [1, y], [0] * (k + 1) + [1]]
        out, v = core.ladder(U, 'alg', Ds=(60, 120), cap=4000, kblock=k)
        if not out or v == 'halt': continue
        trip = any(i['triple'] for _, i in out); z = any(i['zero'] is not None and i['zero'] < 50 for _, i in out)
        if trip or z: continue
        print(v, (a1, b1, a2, b2, y), U, core.summarize(out, v), 'first_out', [i.get('first_out') for _, i in out], flush=True)
        found += 1
        if found >= maxprint: sys.exit(0)
