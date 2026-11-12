"""T9: YES-side validation and tightness of the caps. Random seeds t of the pattern of Q0 with true seed order sigma and
transport L (c-vectors). For every grid s: u(s) = |kappa_-|/(|kappa_+| s^2) computed from L, delta-goodness of u(s) w.r.t.
Q0's walls, observed descent steps, cap N(Q0, sigma, s^2). A violation (steps > cap at a delta-good s) would refute
the cap. usage: python3 t9_capcheck.py OUT SEED NTASKS"""
import sys, json, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/descent/code')
from multiprocessing import Pool
import mutation_acyclic as M
import mpmath as mp
import dlib, caps

def task(args):
    n, W, Lm, seed = args; mp.mp.dps = 60
    rng = random.Random(seed)
    B0 = dlib.rand_acyclic(n, W, rng); B, C, path = dlib.random_seed(B0, Lm, rng)
    if not M.is_connected(B) or M.is_acyclic(B): return dict(seed=seed, skip=True)
    try:
        QA = caps.QAxis(B0)
    except AssertionError as e:
        return dict(seed=seed, skip=True, why=str(e))
    sig = dlib.seed_order(B0, B, C); od = M.ExactOrder(B, sig)
    if od.type != 'wild': return dict(seed=seed, skip=True)
    sp = dlib.Spec(B, sig)
    # transport: e_a -> w_a = c-vector of label sigma_a (column), in Q0 = topologically labelled B0 coordinates
    # (dlib.rand_acyclic gives b_ij >= 0 for i < j, so QAxis's relabelling is the identity)
    assert QA.Q == B0
    w = [[C[i][sig[a]] for i in range(n)] for a in range(n)]
    # kappa_+-: lam_+(e_a) = kappa_+ l^+(w_a), l^+ = chi(y^-, .) = -p ; lam_-(e_a) = kappa_- l^-(w_a), l^- = -q
    a0 = max(range(n), key=lambda a: abs(QA.p(w[a])))
    kp = sp.lp[a0] / (-QA.p(w[a0])); km = sp.lm[a0] / (-QA.q(w[a0]))
    gd = QA.g_delta(); ell = QA.ell; rows = []; viol = 0
    walls = [x for x in QA.logu_P]
    for s in od.grid()[1:]:
        th = mp.mpf(s.numerator) ** 2 / mp.mpf(s.denominator) ** 2
        u = abs(km) / (abs(kp) * th); lu = mp.log(u)
        dist = min(abs(mp.fmod(lu - x + 100 * ell, ell)) for x in walls)
        dist = min(dist, ell - dist)
        good = dist >= QA.delta
        cap, info = caps.cap_for(od, QA, s * s)
        st, G, H = dlib.descent_f(sp.U, sp.phi(s), N_cap=10 ** 6)
        if good and st['steps'] > cap: viol += 1
        rows.append((st['steps'], float(cap), bool(good), float(dist / ell)))
    return dict(seed=seed, n=n, W=W, L=Lm, B0=M.upper(B0), u=M.upper(B), viol=viol, g=float(gd), rows=rows)

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed0); tasks = []
    for t in range(nt):
        tasks.append((rng.choice([3, 4, 4, 5, 5]), rng.choice([1, 2, 3]), rng.choice([2, 4, 6, 8, 10, 12]), seed0 * 100000 + t))
    with Pool(2) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
