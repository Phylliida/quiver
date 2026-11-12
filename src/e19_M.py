"""Numeric check of Theorem M' on the preprojective component:
Hom(P_i, tau^{-m} P_j) != 0, (m, j) != (0, i)   =>   u(P_i) > u(tau^{-m} P_j),   u(P_i) = y^-_i / (rho^2 y^+_i), u(tau^{-m}X) = rho^{-2m} u(X).
Conventions: Q acyclic, arrows i->j for i<j, U = 1 - N, chi(x,y) = x^T U y, Phi = -U^{-1}U^T, p_j = U^{-T} e_j, Hom(P_i, M) = M_i."""
import sys, random
sys.path.insert(0, 'src')
from e19_axis import *
mp.dps = 60

def perron(U):
    n = len(U); c = coxeter(U); cp = charpoly(c)
    roots = sorted(polyroots(cp, maxsteps=2000, extraprec=400), key=lambda z: -abs(z))
    rho = roots[0]
    if abs(rho.imag) > mpf(10)**(-30) or rho.real <= 1 + mpf(10)**(-20): return None
    rho = rho.real; cm = mpm(c)
    def right(mu):
        v = kernel_vec(cm - mu*mpm(ident(n)))
        s = max(v, key=abs); v = [x/s for x in v]
        return v
    return rho, right(rho), right(1/rho), c

def check(B, M=6):
    n = len(B); U = companion(B, list(range(n)))
    pd = perron(U)
    if pd is None: return None
    rho, yp, ym, c = pd
    assert all(x > 0 for x in yp) and all(x > 0 for x in ym), "Ringel positivity"
    u = [ym[i]/(rho**2*yp[i]) for i in range(n)]
    Ui = inv_unitri(U); P = [list(Ui[j]) for j in range(n)]      # P[j] = p_j = U^{-T} e_j = row j of U^{-1}
    # Phi^{-1} = -U^{-T} U
    cinv = [[-x for x in r] for r in mul(tr(Ui), U)]
    viol = 0; pairs = 0; margin = None
    for j in range(n):
        v = P[j]
        for m in range(M+1):
            if m: v = [sum(cinv[i][k]*v[k] for k in range(n)) for i in range(n)]
            assert all(x >= 0 for x in v), "preprojective dimension vector"
            for i in range(n):
                if v[i] > 0 and not (m == 0 and i == j):
                    pairs += 1; ratio = u[i]/(u[j]/rho**(2*m))
                    if ratio <= 1: viol += 1
                    if margin is None or ratio < margin: margin = ratio
    return pairs, viol, margin

if __name__ == '__main__':
    trials = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rnd = random.Random(seed); tot = 0; viol = 0; nw = 0; worst = None; done = 0
    for t in range(trials):
        n = rnd.choice([3, 4, 5, 6, 7]); W = rnd.choice([1, 2, 3, 6])
        B = rand_acyclic(n, W, rnd)
        r = check(B)
        if r is None: nw += 1; continue
        done += 1; tot += r[0]; viol += r[1]
        if r[1]: print('VIOLATION', tuple_from_mat(B), r)
        if worst is None or r[2] < worst[0]: worst = (r[2], n, tuple_from_mat(B))
    print('quivers', done, 'nonwild', nw, 'pairs', tot, 'violations', viol, 'min ratio u(A)/u(B)', float(worst[0]), worst[1:])
