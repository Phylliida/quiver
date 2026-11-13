"""u6: which top-reduction problems occur in real descents? Float ACCEL-R (accel/code/accelr.py logic) at the
selected class O+ on E1/E2-type instances with n = 4 (rank-3 episodes) and n = 5; for every episode with
|S| = 3 record: type of the Gram matrix A of S (finite/affine/Lorentzian, entries), causal type of z (projection
of y to span S: N = p^T A^{-1} p; future/past via the Perron vector u of 2I - A), and whether the episode ended with
y below some sigma in S with (y, sigma) > 0 (the situation not covered by fact (b) of Theorem G).
usage: u6_episodes.py OUT SEED0 NTASKS"""
import sys, json, random, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from multiprocessing import Pool
import mpmath as mp
import alib, algn, e1_adv, e2_deep, accelr
import mutation_acyclic as M

def classify(A, p):
    r = len(A); a = [[mp.mpf(x) for x in row] for row in A]
    d = mp.det(mp.matrix(a))
    ent = tuple(sorted(-A[i][j] for i in range(r) for j in range(i + 1, r)))
    if abs(d) < 1e-9: return ent, 'affine/degenerate', None
    Ai = mp.matrix(a) ** -1
    N = sum(p[i] * Ai[i, j] * p[j] for i in range(r) for j in range(r))
    K = mp.matrix([[2 * (i == j) - A[i][j] for j in range(r)] for i in range(r)])
    E, V = mp.eig(K)
    k = max(range(r), key=lambda t: mp.re(E[t]))
    u = [abs(mp.re(V[i, k])) for i in range(r)]
    if d > 0: return ent, 'finite', None
    cz = sum(u[i] * p[i] for i in range(r))      # (z, c), c = sum u_i alpha_i future timelike in C
    if abs(N) < 1e-9 * (1 + sum(x * x for x in p)): typ = 'light'
    elif N > 0: typ = 'space'
    else: typ = 'future' if cz < 0 else 'past'
    return ent, 'lorentz', typ

def run(U, Phi, n, recs):
    st = algn.State(U, Phi); thr = 2
    def rec(I):
        while True:
            if not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I))): return
            bt = accelr.best_thick(st, I, thr)
            if bt is not None:
                if bt[1] == 'pair':
                    _, _, x, y, (b1, h1, b2, h2, k) = bt; st.set_row(x, b1, h1); st.set_row(y, b2, h2)
                else: st.move(bt[2], bt[3])
                continue
            y = max(I, key=lambda i: st.H[i]); low = [i for i in I if i != y]
            rec(low)
            if len(low) == 3:
                A = [[int(round(float(st.Gs[a][b]))) for b in low] for a in low]
                p = [int(round(float(st.Gs[y][s]))) for s in low]
                ent, cls, typ = classify(A, p)
                f, j = accelr.reduce_top(st, y, low, {}, 2 * n)
                below = any(st.Gs[y][s] > 0 and st.H[y] < st.H[s] for s in low)
                thick_next = accelr.best_thick(st, I, thr) is not None
                recs.append(dict(ent=ent, cls=cls, typ=typ, fir=f, below=below, thick_next=thick_next,
                                 obtuse_after=not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I)))))
            else:
                accelr.reduce_top(st, y, low, {}, 2 * n)
    rec(list(range(n)))

def task(seed):
    rng = random.Random(seed)
    for _ in range(50):
        if rng.random() < 0.5: kind, n, B0, path = e1_adv.make(rng)
        else: n, B0, path = e2_deep.make(rng)
        if n in (4, 5): break
    else: return dict(seed=seed, skip='n')
    B, C = alib.run_path(B0, path)
    if not M.is_connected(B) or M.is_acyclic(B) or alib.beta(B).bit_length() > 150: return dict(seed=seed, skip=1)
    try:
        sp, why = alib.select_spec(B, C)
    except Exception as ex: return dict(seed=seed, skip='spec')
    if sp is None or sp.type != 'wild': return dict(seed=seed, skip='notwild')
    recs = []
    for s, Phi in alib.phis(sp):
        try: run(sp.U, Phi, n, recs)
        except Exception as ex: recs.append(dict(err=str(ex)[:80]))
    return dict(seed=seed, n=n, eps=recs)

if __name__ == '__main__':
    out, s0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(48) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
