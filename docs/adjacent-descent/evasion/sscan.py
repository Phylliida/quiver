"""s-scan spike analysis for V = 0 inputs.  For random U (rank n, entries in [-W, W]) with V = 0 (exact),
scan psi_s = s lam+ + lam-/s on a log-grid of s in [0.25, 4] (D = 40, cap 1500); at step-count spikes refine
s (3 zoom levels) and classify the long run at the refined s (D = 60, cap 6000): Z = particles with height
< 1e-12 * max, the A-form on the Z vectors (rank, signature), rank-1 triple / R1-pair among them.
usage: sscan.py n count seed W"""
import sys, random, math, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
from mpmath import mp, mpf
n, count, seed, W = map(int, sys.argv[1:5]); rng = random.Random(seed)
NG = 300
grid = [0.25 * 16 ** (i / (NG - 1)) for i in range(NG)]

def lam(U, dps=90):
    mp.dps = dps
    p1, e1 = core.psi_float(U, '1', dps)        # s = 1: lam+ + lam-
    p2, e2 = core.psi_float(U, '2', dps)        # 2 lam+ + lam-/2
    if p1 is None or p2 is None: return None
    lp = [(2 * b - a) / mpf(3) * 2 / 2 for a, b in zip(p1, p2)]
    # solve: p1 = lp + lm, p2 = 2 lp + lm/2  =>  lp = (2 p2 - p1)/3, lm = p1 - lp
    lp = [(2 * b - a) / 3 for a, b in zip(p1, p2)]; lm = [a - l for a, l in zip(p1, lp)]
    return lp, lm

def steps_at(U, lp, lm, s, D, cap):
    mp.dps = D + 30; sv = mpf(s)
    psi = [int(mp.nint((sv * a + b / sv) * mpf(10) ** D)) for a, b in zip(lp, lm)]
    if min(abs(x) for x in psi) < 10 ** (D // 2): return None
    return core.run(U, psi, D, cap=cap, keep_C=True)

def classify(info, U):
    h = info['h']; S = info['S']; mx = max(h)
    Z = [i for i in range(n) if h[i] < mx * 10 ** -12]
    A = [[S[a][b] for b in Z] for a in Z]
    sig = core.sig_int(A) if Z else (0, 0, 0)
    tri = core.triple_fire(S, n)
    pairs = [(a, b, S[a][b]) for a in Z for b in Z if a < b and S[a][b] >= 3]
    return 'Z=%s sigZ=%s tri=%s pairsZ(al>=3)=%s' % (Z, sig, tri, pairs)

tally = {}; t0 = time.time()
for t in range(count):
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-W, W)
    try: vd = core.vdata(U)
    except Exception: continue
    if vd.get('dimV') != 0: tally['V!=0'] = tally.get('V!=0', 0) + 1; continue
    L = lam(U)
    if L is None: tally['noeig'] = tally.get('noeig', 0) + 1; continue
    lp, lm = L
    st = []
    for s in grid:
        info = steps_at(U, lp, lm, s, 40, 1500)
        st.append(info['steps'] if info else 0)
    med = sorted(st)[NG // 2]
    spikes = [i for i in range(1, NG - 1) if st[i] >= max(st[i - 1], st[i + 1]) and st[i] > max(200, 6 * med)]
    tally['V=0'] = tally.get('V=0', 0) + 1
    for i in spikes[:4]:
        lo, hi = grid[i - 1], grid[i + 1]; best = grid[i]
        for lev in range(3):
            sub = [lo + (hi - lo) * q / 30 for q in range(31)]
            vals = []
            for s in sub:
                info = steps_at(U, lp, lm, s, 40 + 20 * lev, 3000)
                vals.append((info['steps'] if info else 0, s))
            m, best = max(vals)
            w = (hi - lo) / 30; lo, hi = best - w, best + w
        info = steps_at(U, lp, lm, best, 60, 6000)
        tally['spike'] = tally.get('spike', 0) + 1
        print('SPIKE', U, 's*~%.9f' % best, 'steps(D60)', info['steps'], info['status'], classify(info, U), flush=True)
    if t % 20 == 0: print('progress', t, tally, '%.0fs' % (time.time() - t0), flush=True)
print('SUMMARY', n, W, tally, flush=True)
