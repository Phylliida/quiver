"""Entry growth in the certified non-terminating runs D and E of the user's first-found adjacent
descent (TERMINATION.md §9.3, §10), at the user's algebraic s = 2^(1/(2(n+1))).

Replays descend_adjacent exactly as in user-impl/is_mutation_acyclic_adj.sage: integer lattice
data, heights in mpmath at high precision; stops when the smallest height gets within 10^(-dps/3)
of zero (precision guard), or after MAXSTEPS. Prints, per step bucket, log10 max|entry| and
log10 min height, and a least-squares growth rate per step.
Usage: python3 entry_growth.py [dps] [maxsteps] [profile_every]
"""
import sys, itertools, math
from mpmath import mp, mpf, eig, matrix as mpm, log10

def inv_unitri(U):
    n = len(U); X = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(j - 1, -1, -1):
            X[i][j] = -sum(U[i][k] * X[k][j] for k in range(i + 1, j + 1))
    return X

def beacon(U, s):
    n = len(U); Ui = inv_unitri(U)
    c = [[-sum(Ui[i][k] * U[j][k] for k in range(n)) for j in range(n)] for i in range(n)]  # -U^-1 U^T
    E, ER = eig(mpm([[c[j][i] for j in range(n)] for i in range(n)]))   # eig of c^T = left eig of c
    idx = sorted(range(n), key=lambda k: abs(E[k]))
    kp, km = idx[-1], idx[0]
    assert abs(abs(E[idx[-2]]) - abs(E[kp])) > mpf(10) ** (-20), 'tie'
    def norm(k):
        v = [ER[r, k].real for r in range(n)]
        f = next(x for x in v if abs(x) > mpf(10) ** (-mp.dps // 2))
        return [x / f for x in v]
    vp, vm = norm(kp), norm(km)
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = [list(r) for r in zip(*Ui)]
    x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    if sum(w[i] * x[i] for i in range(n)) < 0: vm = [-t for t in vm]
    return [s * vp[k] + vm[k] / s for k in range(n)], E[kp].real

def run(U, maxsteps, label):
    n = len(U); s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
    psi, rho = beacon(U, s)
    ht = lambda v: sum(v[k] * psi[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if ht(v) < 0 else v for v in C]
    guard = mpf(10) ** (-(mp.dps // 3))
    rec = []   # (step, max entry, min height)
    for st in range(maxsteps):
        G = [[sum(C[a][p] * U[p][q] * C[b][q] for p in range(n) for q in range(n)) for b in range(n)] for a in range(n)]
        P = [[False] * n for _ in range(n)]
        for a in reversed(range(n)):
            for b in range(a + 1, n):
                P[a][b] = G[a][b] != 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b))
        found = None
        for a, b in itertools.combinations(range(n), 2):
            al = G[a][b]
            if al <= 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
            L = [r for r in range(a + 1, b) if P[r][b]]; R = [r for r in range(a + 1, b) if not P[r][b]]
            rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]; p = a + len(L)
            for mv, pv in ((b, a), (a, b)):
                r = [C[mv][k] - al * C[pv][k] for k in range(n)]
                hr, hm = ht(r), ht(C[mv])
                if abs(hr) < hm:
                    v = [-t for t in r] if hr < 0 else r
                    if mv == b: rows[p], rows[p + 1] = v, C[a]
                    else: rows[p], rows[p + 1] = C[b], v
                    found = rows; break
            if found: break
        if not found:
            print(label, 'stalls/ends at step', st); break
        C = found
        mx = max(abs(t) for v in C for t in v); mh = min(ht(v) for v in C)
        rec.append((st + 1, mx, mh))
        if mh < guard:
            print(label, 'precision guard reached at step', st + 1); break
    print(label, 'rho =', mp.nstr(rho, 12), ' steps recorded:', len(rec))
    marks = [1, 2, 5, 10, 20, 50] + list(range(100, len(rec) + 1, PROFILE)) + [len(rec)]
    for k in sorted(set(marks)):
        if k <= len(rec):
            st, mx, mh = rec[k - 1]
            print('  step %6d  log10 max|entry| = %8.2f   log10 min height = %9.2f' % (st, math.log10(mx), float(log10(mh))))
    # growth fit on the second half
    pts = [(st, math.log10(mx)) for st, mx, _ in rec[len(rec) // 2:]]
    if len(pts) > 2:
        xm = sum(p[0] for p in pts) / len(pts); ym = sum(p[1] for p in pts) / len(pts)
        sl = sum((p[0] - xm) * (p[1] - ym) for p in pts) / sum((p[0] - xm) ** 2 for p in pts)
        print('  fitted growth (2nd half): %.5f decimal digits/step  (factor %.4f per step)' % (sl, 10 ** sl))
    return rec

PROFILE = 400
if __name__ == '__main__':
    if len(sys.argv) > 3: PROFILE = int(sys.argv[3])
    mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    maxsteps = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    U_m = [[1, 2, 2, -2, -3], [0, 1, 2, 0, -3], [0, 0, 1, 2, 0], [0, 0, 0, 1, -3], [0, 0, 0, 0, 1]]
    run(U_m, maxsteps, 'D (U_m)')
    B_E = [[0, 2, 1, -1, -1, 0], [-2, 0, 0, 0, -2, 0], [-1, 0, 0, -2, 0, 2], [1, 0, 2, 0, 2, -2], [1, 2, 0, -2, 0, 2], [0, 0, -2, 2, -2, 0]]
    o = (4, 0, 1, 2, 5, 3); n = 6
    U_E = [[1 if a == b else (-B_E[o[a]][o[b]] if a < b else 0) for b in range(n)] for a in range(n)]
    run(U_E, maxsteps, 'E (B_E @ SELECT order)')
