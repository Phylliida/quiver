import sys, random
sys.path.insert(0, 'src')
from e19_axis import *
def T1b(trials=400, seed=2):
    rnd = random.Random(seed); bad = 0; tot = 0; signbad = 0; worst = None
    for t in range(trials):
        n = rnd.choice([3, 4, 5, 6]); B = rand_acyclic(n, rnd.choice([2, 3, 5, 9]), rnd)
        U = companion(B, list(range(n))); ad = axis_data(U)
        if ad is None: continue
        rho, lp, lm = ad
        Ui = inv_unitri(U)
        P = [[Ui[i][k] for k in range(n)] for i in range(n)]     # p_i = i-th row of U^{-1}
        a = [sum(lp[k]*P[i][k] for k in range(n)) for i in range(n)]
        b = [sum(lm[k]*P[i][k] for k in range(n)) for i in range(n)]
        if not (all(x*a[0] > 0 for x in a) and all(x*b[0] > 0 for x in b)): signbad += 1; continue
        tt = [abs(b[i]/a[i]) for i in range(n)]
        tot += 1; ok = True
        for i in range(n):
            for j in range(n):
                if B[i][j] > 0:      # arrow i -> j : P_j -> P_i irreducible
                    r = tt[i]/tt[j]
                    m = min(r - 1, rho*rho - r)
                    if worst is None or m < worst[0]: worst = (m, tuple_from_mat(B), i, j)
                    if not (1 < r < rho*rho): ok = False
        if not ok:
            bad += 1
            if bad <= 3: print("  M fails:", tuple_from_mat(B), [mp.nstr(x, 6) for x in tt], mp.nstr(rho, 8))
    print("T1b: tested", tot, "M-violations", bad, "sign-anomalies", signbad, "worst margin", mp.nstr(worst[0], 5), worst[1:])
T1b()
