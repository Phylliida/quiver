"""T4b (sparse quivers, large diameter): u-spread of the transjective c-vectors of random seeds, in acyclic coordinates of the initial quiver Q0.
u = p/q with p = -chi_0(y^-, .), q = -chi_0(y^+, .) (writeup Lemma perron); spread in periods = (max - min) log u / log rho^2.
Also: spread of tau-levels. usage: python3 t4_uspread.py SEED NTRIALS [nmax] [Lmax]"""
import sys, random, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/descent/code')
import mutation_acyclic as M
import mpmath as mp
import dlib
mp.mp.dps = 30
SPARSE = 0.35

def perron(B0):
    n = len(B0); U0 = M.companion(B0, list(range(n))); c = M.coxeter(U0)
    A = mp.matrix(c); E, ER = mp.eig(A)
    i = max(range(n), key=lambda k: abs(E[k])); rho = E[i]
    if abs(mp.im(rho)) > 1e-20 or mp.re(rho) <= 1 + 1e-12: return None
    rho = mp.re(rho)
    j = min(range(n), key=lambda k: abs(E[k] - 1 / rho))
    yp = [mp.re(ER[a, i]) for a in range(n)]; ym = [mp.re(ER[a, j]) for a in range(n)]
    if yp[0] < 0: yp = [-x for x in yp]
    if ym[0] < 0: ym = [-x for x in ym]
    if min(yp) <= 0 or min(ym) <= 0: return None
    chi = lambda x, y: sum(x[a] * U0[a][b] * y[b] for a in range(n) for b in range(n))
    return rho, U0, yp, ym, chi

def diam(B):
    n = len(B); D = [[0 if i == j else 99 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if B[i][j]: D[i][j] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n): D[i][j] = min(D[i][j], D[i][k] + D[k][j])
    return max(max(r) for r in D)

def spread(B0, C, P):
    rho, U0, yp, ym, chi = P; n = len(B0); ell = 2 * mp.log(rho); us = []; reg = 0
    for v in range(n):
        w = [C[i][v] for i in range(n)]
        p = -chi(ym, w); q = -chi(yp, w)
        if p * q > 0: us.append(mp.log(p / q) / ell)
        else: reg += 1
    if len(us) < 2: return 0.0, reg, len(us)
    return float(max(us) - min(us)), reg, len(us)

if __name__ == '__main__':
    seed, T = int(sys.argv[1]), int(sys.argv[2]); nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 7
    Lmax = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    rng = random.Random(seed); worst = {}; hist = {}; tot = 0
    for t in range(T):
        n = rng.randint(3, nmax); W = rng.choice([1, 2, 3, 4]); L = rng.randint(1, Lmax)
        B0 = dlib.rand_acyclic(n, W, rng, p=SPARSE)
        try: P = perron(B0)
        except Exception: continue
        if P is None: continue
        B, C, path = dlib.random_seed(B0, L, rng)
        s, reg, nt = spread(B0, C, P); tot += 1
        k = (n, L // 10); hist.setdefault(k, []).append(s)
        D = diam(B0)
        rel = s - D
        if rel > worst.get(n, (-99,))[0]: worst[n] = (rel, s, D, M.upper(B0), path, reg, nt)
        if rel > 1e-6: print('SPREAD>DIAM', n, s, D, M.upper(B0), path, flush=True)
        if t % 500 == 0: print('progress', t, {n: round(worst[n][0], 3) for n in worst}, flush=True)
    print('trials', tot)
    for k in sorted(hist):
        v = sorted(hist[k]); print('n=%d L in [%d,%d): count %d  median %.3f  p99 %.3f  max %.3f' % (k[0], 10 * k[1], 10 * k[1] + 10, len(v), v[len(v) // 2], v[int(0.99 * (len(v) - 1))], v[-1]))
    for n in sorted(worst): print('worst (spread - diam) n=%d' % n, worst[n])
