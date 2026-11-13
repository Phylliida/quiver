"""E5: which top-reduction problems occur at frames, in every rank?  Float ACCEL-R (accel/code/accelr.py logic, as
in ug/code/u6_episodes.py) at the selected class O+ on E1/E2-type instances, n = 4..9.  For every episode (top
reduction of y modulo W_S, S = I - {y} obtuse) record r = |S|, the exact inertia of the Gram matrix A_S (integer
entries), the inertia of the Gram matrix of the whole state (= signature of the symmetrised Euler form of Q_0),
and the causal type of z (projection of y to span S) when A_S is nondegenerate with one negative eigenvalue.
usage: e5_frames.py OUT SEED0 NTASKS"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from multiprocessing import Pool
from fractions import Fraction as Fr
import alib, algn, e1_adv, e2_deep, accelr
import mutation_acyclic as M
from slpr import inertia


def ztype(A, p):
    """for nondegenerate A with one negative eigenvalue: causal type of z = A^{-1} p (exact)."""
    r = len(A)
    from affine import solve_fr
    z = solve_fr(A, p)
    N = sum(z[i] * p[i] for i in range(r))         # (z, z) = p^T A^{-1} p
    if N > 0:
        return 'space'
    # future / past: compare with the Perron-type vector: sign of (z, c), c = sum_i alpha_i * w_i where w > 0
    # is any positive vector with A w < 0 if it exists; use w = all-ones iterated (float exploration only)
    w = [1.0] * r
    for _ in range(200):
        v = [w[i] + sum((2 * (i == j) - A[i][j]) * w[j] for j in range(r)) for i in range(r)]
        s = max(v)
        w = [x / s for x in v]
    cz = sum(w[i] * p[i] for i in range(r))
    if N == 0:
        return 'null' if any(p) else 'zero'
    return 'future' if cz < 0 else 'past'


def run(U, Phi, n, recs):
    st = algn.State(U, Phi)
    thr = 2
    full = [[int(round(float(st.Gs[a][b]))) for b in range(n)] for a in range(n)]
    amb = inertia(full)

    def rec(I):
        while True:
            if not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I))):
                return
            bt = accelr.best_thick(st, I, thr)
            if bt is not None:
                if bt[1] == 'pair':
                    _, _, x, y, (b1, h1, b2, h2, k) = bt
                    st.set_row(x, b1, h1)
                    st.set_row(y, b2, h2)
                else:
                    st.move(bt[2], bt[3])
                continue
            y = max(I, key=lambda i: st.H[i])
            low = [i for i in I if i != y]
            rec(low)
            A = [[int(round(float(st.Gs[a][b]))) for b in low] for a in low]
            p = [int(round(float(st.Gs[y][s]))) for s in low]
            ine = inertia(A) if len(low) >= 1 else (0, 0, 0)
            zt = ztype(A, p) if (ine[1] == 1 and ine[2] == 0) else None
            f, j = accelr.reduce_top(st, y, low, {}, 2 * n)
            recs.append(dict(r=len(low), inert=ine, amb=amb, zt=zt, fir=f,
                             maxent=max([-A[a][b] for a in range(len(low)) for b in range(len(low)) if a != b] or [0])))
    rec(list(range(n)))


def task(seed):
    rng = random.Random(seed)
    for _ in range(80):
        if rng.random() < 0.5:
            kind, n, B0, path = e1_adv.make(rng)
        else:
            n, B0, path = e2_deep.make(rng)
        if 4 <= n <= 9:
            break
    else:
        return dict(seed=seed, skip='n')
    B, C = alib.run_path(B0, path)
    if not M.is_connected(B) or M.is_acyclic(B) or alib.beta(B).bit_length() > 150:
        return dict(seed=seed, skip=1)
    try:
        sp, why = alib.select_spec(B, C)
    except Exception:
        return dict(seed=seed, skip='spec')
    if sp is None or sp.type != 'wild':
        return dict(seed=seed, skip='notwild')
    recs = []
    for s, Phi in alib.phis(sp):
        try:
            run(sp.U, Phi, n, recs)
        except Exception as ex:
            recs.append(dict(err=str(ex)[:80]))
    return dict(seed=seed, n=n, eps=recs)


if __name__ == '__main__':
    out, s0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(40) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n')
            f.flush()
