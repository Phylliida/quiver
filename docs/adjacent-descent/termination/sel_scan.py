"""Scan the kerB suspects at SELECT's order: locate the Markov block whose alternating vector is in ker B and
test whether it sits at positions 0-2 with Theorem 9.3's hypotheses (V) and (chain)."""
import sys, ast, glob
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '.')
import user_v2_sim as S, sympy
seen = {}
for f in sorted(glob.glob('ffh/sel_kerB_*.log')):
    for line in open(f):
        if not line.startswith('SUSPECT'): continue
        i = line.index('[['); j = line.index(']]', i) + 2; B = ast.literal_eval(line[i:j])
        k = line.index('order', j) + 6; l = line.index(']', k) + 1; order = ast.literal_eval(line[k:l])
        key = (str(B), str(order)); seen.setdefault(key, []).append(line[l:l + 70].strip())
print('distinct suspects', len(seen))
rows = []
for (Bs, os_), runs in seen.items():
    B = ast.literal_eval(Bs); order = ast.literal_eval(os_); n = len(B)
    U = S.companion(B, order); Um = sympy.Matrix(U); Bu = Um.T - Um
    ker = Bu.nullspace()
    blocks = []
    for p in range(n - 2):
        e = [U[p][p + 1], U[p][p + 2], U[p + 1][p + 2]]
        if all(abs(x) == 2 for x in e) and e[0] * e[1] * e[2] == 8:
            d1 = 1 if e[0] == 2 else -1; d2 = 1 if e[1] == 2 else -1
            beta = [0] * n; beta[p], beta[p + 1], beta[p + 2] = 1, -d1, d2
            inker = (Bu * sympy.Matrix(beta)).is_zero_matrix
            blocks.append((p, inker))
    rows.append((n, order, blocks, len(runs), B))
from collections import Counter
print(Counter(tuple(b for b in r[2]) for r in rows).most_common(10))
for r in rows:
    if any(p == 0 and ik for p, ik in r[2]): print('FRONT K=0 block:', r[0], r[4], r[1], r[2], r[3])
print('--- blocks with prefix chi-orthogonal to the block (U_ab = 0 for a < p, b in block) ---')
for r in rows:
    n, order, blocks, nr, B = r; U = S.companion(B, order)
    for p, ik in blocks:
        if ik and all(U[a][b] == 0 for a in range(p) for b in range(p, p + 3)):
            print('ORTHO-PREFIX', n, B, order, 'block at', p, 'runs', nr)
