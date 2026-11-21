"""Along a first-found run, record for block-outside pairs (a in block, j outside) whether they are
candidates (G_aj > 0 and wiggle-adjacent) before the chosen move, and the admissibility ratios
G h_a / (2 h_j) (sigma moves j) and G h_j / (2 h_a) (sigma^-1 moves a): admissible iff ratio < 1.
Also counts distinct block configurations (Gram of block + 2x2 minors of r)."""
import sys, ast
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
from fractions import Fraction
U = ast.literal_eval(sys.argv[1]); k = int(sys.argv[2]); D = int(sys.argv[3]); cap = int(sys.argv[4])
n = len(U)
psi, _ = core.psi_fixed(U, sys.argv[5] if len(sys.argv) > 5 else 'alg', D)
# replicate run but inspect each state
A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
info = core.run(U, psi, D, cap=0, kblock=k)
S, h, C, ident = info['S'], info['h'], info['C'], info['ident']
tolden = 10 ** ((2 * D) // 3)
mincand = None; ncand = 0; nadm = 0; worst = []
for step in range(cap):
    P = core.prec_rel(S, n)
    # scan in order, stop at the chosen move
    chosen = None
    for a in range(n - 1):
        for b in range(a + 1, n):
            al = S[a][b]
            if al <= 0: continue
            if any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
            outpair = (ident[a] >= k) != (ident[b] >= k)
            adm = False
            for moved, pivot in ((b, a), (a, b)):
                hm = h[moved]; hr = hm - al * h[pivot]
                if (hm - abs(hr)) * tolden > hm: adm = True; break
            if outpair:
                ncand += 1
                ib, io = (a, b) if ident[a] < k else (b, a)
                r1 = Fraction(al * h[ib], 2 * h[io]); r2 = Fraction(al * h[io], 2 * h[ib])
                m = min(r1, r2)
                if mincand is None or m < mincand: mincand = m
                if adm: nadm += 1
                if len(worst) < 5 and m < 3: worst.append((step, a, b, al, float(r1), float(r2)))
            if adm: chosen = (a, b); break
        if chosen: break
    if chosen is None: break
    info = core.run(U, psi, D, cap=1, start=C, kblock=None)
    # NOTE: restart loses ident; recompute ident by matching vectors
    newC = info['C']
    oldmap = {tuple(v): ident[i] for i, v in enumerate(C)}
    newid = []
    for v in newC:
        t = tuple(v)
        newid.append(oldmap.get(t, oldmap.get(tuple(-x for x in t), None)))
    missing = [i for i, x in enumerate(newid) if x is None]
    used = set(x for x in newid if x is not None)
    gone = [x for x in ident if x not in used]
    for i, x in zip(missing, gone): newid[i] = x
    S, h, C, ident = info['S'], info['h'], newC, newid
print('steps', step, 'outside candidates examined', ncand, 'admissible', nadm, 'min ratio', float(mincand) if mincand else None, 'worst', worst)
