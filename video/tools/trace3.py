"""Trace the decider on small examples to get numbers for the video."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic_float as M
from mpmath import mpf

def show(B): return [B[i][j] for i in range(len(B)) for j in range(i+1, len(B))]

def trace_descent(U, phi):
    n = len(U); S = M.sym(U)
    G = [[int(i == j) for i in range(n)] for j in range(n)]
    ht = lambda v: sum(phi[k]*v[k] for k in range(n))
    for i in range(n):
        if ht(G[i]) < 0: G[i] = [-x for x in G[i]]
    steps = [[list(r) for r in G]]
    while True:
        Gs = [[sum(G[i][a]*S[a][b]*G[j][b] for a in range(n) for b in range(n)) for j in range(n)] for i in range(n)]
        h = [ht(v) for v in G]; best = None
        for i in range(n):
            for j in range(n):
                a = Gs[i][j]
                if i == j or a <= 0: continue
                nh = abs(h[i] - a*h[j])
                if nh < h[i]*(1-mpf(10)**-30) and (best is None or h[i]-nh > best[0]): best = (h[i]-nh, i, j, a)
        if best is None: return steps, Gs
        _, i, j, a = best
        v = [G[i][k] - a*G[j][k] for k in range(n)]
        if ht(v) < 0: v = [-x for x in v]
        G[i] = v; steps.append(([list(r) for r in G], (i, j, a)))

if __name__ == '__main__':
    B0 = [[0,2,2],[-2,0,2],[-2,-2,0]]
    B = B0
    for k in [1, 0, 2, 1]:
        B = M.mutate(B, k); print('after mu', k+1, show(B))
    r = M.decide(B)
    print(r, r.certificate)
    od = M.OrderData(B, r.certificate['order'])
    print('U', od.U, 'rho', float(od.rho))
    print('lam+', [float(x) for x in od.lam_p], 'lam-', [float(x) for x in od.lam_m])
    s = r.certificate['s']; sm = mpf(s)
    phi = [sm*od.lam_p[k] + od.lam_m[k]/sm for k in range(3)]
    steps, Gs = trace_descent(od.U, phi)
    for st in steps: print(st)
    print('final sym gram', Gs)
