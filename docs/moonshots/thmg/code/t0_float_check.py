"""t0 (float exploration, as u7): check Lemma D' and the repaired episode count of Theorem G on float ACCEL-R
(accel/code/accelr.py logic, top reduction = accelr.reduce_top) at O+ on E1/E2 instances (u7 seeds).
For each episode record (level, h_start, h_end, next event). Checks:
  (D')  every episode directly followed by another episode of the same call has h_end < h_start / 2;
  (E)   E_l <= E_{l-1} + T_l + D_l  (E_{-1} = 1);   (P)  T + D <= Psi_0 = sum_i log2(h_i^0 / h_min).
usage: t0_float_check.py OUT SEED0 NTASKS"""
import sys, json, random, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from multiprocessing import Pool
import mpmath as mp
import alib, algn, e1_adv, e2_deep, accelr
import mutation_acyclic as M

def run(U, Phi, n):
    st = algn.State(U, Phi); thr = 2
    H0 = [st.H[i] for i in range(n)]
    T = [0] * n; E = [0] * n; D = [0] * n; worst = [0.0]; maxrun = [0]
    def rec(I, lev):
        last = None; prev = None; run_ep = 0
        while True:
            if not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I))): return
            bt = accelr.best_thick(st, I, thr)
            if bt is not None:
                T[lev] += 1; last = 'thick'; run_ep = 0
                if bt[1] == 'pair':
                    _, _, x, y, (b1, h1, b2, h2, k) = bt; st.set_row(x, b1, h1); st.set_row(y, b2, h2)
                else: st.move(bt[2], bt[3])
                continue
            if last == 'episode':                      # prev episode is directly followed by this one
                D[lev] += 1; y0, hs, he = prev
                worst[0] = max(worst[0], float(he / hs))
            y = max(I, key=lambda i: st.H[i]); low = [i for i in I if i != y]; hs = st.H[y]
            rec(low, lev + 1)
            accelr.reduce_top(st, y, low, {}, 2 * n)
            E[lev] += 1; last = 'episode'; prev = (y, hs, st.H[y]); run_ep += 1
            maxrun[0] = max(maxrun[0], run_ep)
    rec(list(range(n)), 0)
    hmin = min(st.H)
    Psi0 = sum(float(mp.log(h / hmin, 2)) for h in H0)
    Eok = all(E[l] <= (E[l - 1] if l else 1) + T[l] + D[l] for l in range(n))
    return dict(T=sum(T), D=sum(D), E=E, Psi0=round(Psi0, 3), worst=round(worst[0], 4), maxrun=maxrun[0],
                Eok=Eok, Pok=sum(T) + sum(D) <= Psi0 + 1e-9, oldG=all(e <= sum(T) + 1 for e in E))

def task(seed):
    rng = random.Random(seed)
    if rng.random() < 0.5: kind, n, B0, path = e1_adv.make(rng)
    else: n, B0, path = e2_deep.make(rng)
    B, C = alib.run_path(B0, path)
    if not M.is_connected(B) or M.is_acyclic(B) or alib.beta(B).bit_length() > 150: return dict(seed=seed, skip=1)
    try: sp, why = alib.select_spec(B, C)
    except Exception: return dict(seed=seed, skip='spec')
    if sp is None or sp.type != 'wild': return dict(seed=seed, skip='notwild')
    out = []
    for s, Phi in alib.phis(sp):
        try: out.append(run(sp.U, Phi, n))
        except Exception as ex: out.append(dict(err=str(ex)[:60]))
    return dict(seed=seed, n=n, runs=out)

if __name__ == '__main__':
    out, s0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(40) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
