"""Pair-rule diagnostics (PAIR-RULE.md) along a first-found run of a lattice frame:
(a) first step with D(x,y) = psi(x)^2 + psi(y)^2 - A(x,y) psi(x) psi(y) <= 0 for two state vectors;
(b) else first step with D(x, s_z(y)) <= 0 for state vectors x, y, z (one reflection away);
(c) min over the run of D/(psi(x)psi(y)) over state pairs."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
import ff

def A_(u, v, A): return sum(u[i]*A[i][j]*v[j] for i in range(len(u)) for j in range(len(u)) if A[i][j])

def diag(C0, psi, U, cap):
    n = len(U); A = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if ff.ht(v, psi) < 0 else list(v) for v in C0]
    fa = fb = None; mn = None
    for st in range(cap):
        h = [ff.ht(v, psi) for v in C]; k = len(C)
        for i in range(k):
            for j in range(i+1, k):
                a = A_(C[i], C[j], A); D = h[i]**2 + h[j]**2 - a*h[i]*h[j]
                r = D/(h[i]*h[j]); mn = r if mn is None or r < mn else mn
                if D <= 0 and fa is None: fa = st
        if fa is None and fb is None:
            for z in range(k):
                for i in range(k):
                    for j in range(k):
                        if len({i, j, z}) < 3: continue
                        y = [C[j][t] - A_(C[z], C[j], A)*C[z][t] for t in range(n)]
                        hy = ff.ht(y, psi)
                        if hy == 0: continue
                        D = h[i]**2 + hy**2 - A_(C[i], y, A)*h[i]*hy
                        if D <= 0: fb = st; break
                    if fb is not None: break
                if fb is not None: break
        out = ff.first_found(C, psi, U)
        if out is None: return fa, fb, mn, st
        C = out
    return fa, fb, mn, cap
