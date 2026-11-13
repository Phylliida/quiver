import sys; sys.path.insert(0,'/home/bepis/math/quiver-mutation/docs/moonshots/accel/code'); sys.path.insert(0,'/home/bepis/math/quiver-mutation')
import mutation_acyclic as M, xalgn
from fractions import Fraction
B0 = M.from_upper([2,1,1]); n = 3
od0 = M.ExactOrder(B0, [0,1,2]); U0 = od0.U; S0 = M.sym(U0)
def refl(i, v):
    v = list(v); p = sum(S0[i][j]*v[j] for j in range(n)); v[i] -= p; return v
class Fake: pass
for k in [5, 20, 80, 320]:
    v = [0,0,1]
    for _ in range(k): v = refl(1, v); v = refl(0, v)
    Gam = [[1,0,0],[0,1,0], v]
    od = Fake(); od.R = od0.R; od.n = n; od.U = M.mat_mul(M.mat_mul(Gam, U0), M.transpose(Gam))
    od.lp = [od0.R.reduce(M.lin(g, od0.lp)) for g in Gam]; od.lm = [od0.R.reduce(M.lin(g, od0.lm)) for g in Gam]
    s = od0.grid()[1]
    # exact greedy with trace (re-implementation of descent_gen recording (i,j,alpha,eps))
    g = M.descent_gen(od, s, 10**7, 10**300, None)
    try:
        while True: next(g)
    except StopIteration as e: kind, G = e.value
    # count steps by re-running with chunk=1
    g = M.descent_gen(od, s, 10**7, 10**300, 1); steps = 0
    try:
        while True: next(g); steps += 1
    except StopIteration as e: pass
    r = xalgn.accel(od, s, trace=True)
    same = sorted(map(tuple, G)) == sorted(map(tuple, r['G']))
    print('k', k, 'v', v, 'greedy', kind, steps, '| ACCEL', r['kind'], r['it'], r['trace'], 'same end', same)
