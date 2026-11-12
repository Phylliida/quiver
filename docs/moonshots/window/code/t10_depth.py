"""T10: test the transjective depth lemma  dp(w_k) <= n(|x - x_k| + 1)  (x = log theta / l, x_k = breakpoint of e_k)
at true seed orders, and the improved cap  cap'' = sum_transj (n(|x-x_k|+1) - 1) + sum_regular (ht bound - 1).
usage: python3 t10_depth.py OUT SEED NTASKS"""
import sys, json, random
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
    dlib.set_precision(B, C); mp.mp.dps = max(mp.mp.dps, 60)
    sig = dlib.seed_order(B0, B, C); od = M.ExactOrder(B, sig)
    if od.type != 'wild': return dict(seed=seed, skip=True)
    sp = dlib.Spec(B, sig); L2 = 2 * mp.log(sp.rho)
    try: QA = caps.QAxis(B0)
    except AssertionError: QA = None
    S = M.sym(od.U); rows = []; viol = 0; worst = -99
    for s in od.grid()[1:]:
        th = mp.mpf(s.numerator) ** 2 / mp.mpf(s.denominator) ** 2; x = mp.log(th) / L2
        st, G, H = dlib.descent_f(sp.U, sp.phi(s), N_cap=10 ** 6)
        if st['kind'] != 'obtuse' or M.acyclic_from_gamma(od.U, G) is None: rows.append(None); continue
        Gi = M.int_inverse(G); Sf = M.mat_mul(M.mat_mul(G, S), M.transpose(G))
        Phi = sp.phi(s); hmin = min(H)
        hprov = None
        if QA is not None:
            cp, info = caps.cap_for(od, QA, s * s); hprov = mp.sqrt(th) ** 0 * mp.sqrt(abs(info['kappa'])) * info['g']  # s-normalised
        sq = mp.sqrt(th)
        def shift_bound(k, h):
            best = None
            for m in range(-60, 61):
                hm = abs(sq * sp.rho ** m * sp.lp[k] + sp.lm[k] * sp.rho ** (-m) / sq)
                v = n * abs(m) + hm / h
                if best is None or v < best: best = v
            return best
        dsum = 0; cap2 = 0; capH = 0; cap3 = 0; cap3p = 0; det = []
        for k in range(n):
            a = Gi[k]; a = [abs(v) for v in a]
            d = dlib.depth(a, Sf); dsum += d - 1
            htb = abs(Phi[k]) / hmin   # height bound with the TRUE h_min (best case for the height method)
            capH += htb - 1
            if sp.lp[k] * sp.lm[k] < 0:
                xk = mp.log(-sp.lm[k] / sp.lp[k]) / L2; bound = n * (abs(x - xk) + 1)
                if d > bound: viol += 1
                worst = max(worst, float(d - n * abs(x - xk)))
                cap2 += bound - 1; det.append(('T', d, float(abs(x - xk))))
                cap3 += min(bound, shift_bound(k, hmin)) - 1
                if hprov is not None: cap3p += min(bound, shift_bound(k, hprov)) - 1
            else:
                cap2 += htb - 1; det.append(('R', d, float(htb)))
                b3 = shift_bound(k, hmin)
                if d > b3 + 1e-9: viol += 1000
                cap3 += b3 - 1
                if hprov is not None: cap3p += shift_bound(k, hprov) - 1
        rows.append(dict(steps=st['steps'], depth_sum=dsum, cap2=float(cap2), capH_true=float(capH), cap3_true=float(cap3),
                         cap3_prov=float(cap3p) if hprov is not None else None, capH_prov=float(cp) if hprov is not None else None, det=det))
    return dict(seed=seed, n=n, W=W, L=Lm, u=M.upper(B), viol=viol, worst=worst, rows=rows)

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed0); tasks = []
    for t in range(nt):
        tasks.append((rng.choice([3, 4, 4, 5, 5, 6]), rng.choice([1, 2, 3]), rng.choice([2, 4, 6, 8, 10, 12, 15]), seed0 * 100000 + t))
    with Pool(2) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, tasks, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
