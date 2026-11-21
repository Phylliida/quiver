"""Along the first-found run (dps given), record every pair (a,b) examined BEFORE the chosen move that is a
candidate (G_ab > 0, wiggle-adjacent) and the margin of its moves: ratio new/old height (admissible iff < 1)."""
import sys, ast, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '.')
import user_v2_sim as S, ff, tt
from mpmath import mp, mpf, eig, matrix
src = open('sel_hunt.py').read(); exec('def eigen' + src.split('def eigen')[1].split('def genericity')[0])
def margins(U, s, dps, steps):
    n = len(U); ed = eigen(U, dps); mp.dps = dps
    sv = ff.default_s(n) if s == 'alg' else ff.rat(s); psi = [sv * ed[1][k] + ed[2][k] / sv for k in range(n)]
    ht = lambda v: sum(psi[k] * v[k] for k in range(n) if v[k])
    C = [[int(i == j) for j in range(n)] for i in range(n)]; C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    tol = mpf(10) ** (-(2 * dps) // 3); worst = {}; moves = {}
    for st in range(steps):
        G = [[ff.chi(U, C[a], C[b]) for b in range(n)] for a in range(n)]; P = ff.prec_matrix(G); h = [ht(v) for v in C]
        res = ff.ff_step(U, C, psi, tol)
        if res is None: return st, worst, moves, min(h)
        (a0, b0, kind, al) = res[0]; moves[(a0, b0, kind)] = moves.get((a0, b0, kind), 0) + 1
        for a, b in itertools.combinations(range(n), 2):
            if (a, b) == (a0, b0): break
            al_ = G[a][b]
            if al_ <= 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
            r1 = abs(h[b] - al_ * h[a]) / h[b]; r2 = abs(h[a] - al_ * h[b]) / h[a]
            key = (a, b); worst[key] = min(worst.get(key, (mpf(9), 0))[0], min(r1, r2)), worst.get(key, (0, 0))[1] + 1
        C = res[1]
    return steps, worst, moves, min(h)
if __name__ == '__main__':
    B = ast.literal_eval(sys.argv[1]); order = ast.literal_eval(sys.argv[2]); s = sys.argv[3]; dps = int(sys.argv[4]); steps = int(sys.argv[5])
    U = S.companion(B, order); st, worst, moves, mh = margins(U, s, dps, steps)
    print('steps', st, 'min height', mp.nstr(mh, 5), 'moves', moves)
    print('candidate pairs examined before the chosen move: (a,b): (min new/old ratio, #steps as candidate)')
    for k, (r, c) in sorted(worst.items()): print('  ', k, mp.nstr(r, 8), c)
