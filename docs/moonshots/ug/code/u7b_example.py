"""u7b: print one concrete ACCEL-R call (n = 4) where an episode is followed by another episode without a thick
step (fact (d) of Theorem G fails). Float heights (mpmath, as in accel/code/accelr.py); Gram entries are exact."""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ug/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import u7_thmG_gap as U, alib, algn, accelr, e1_adv, e2_deep
import mutation_acyclic as M
import mpmath as mp

def show(seed):
    rng = random.Random(seed)
    if rng.random() < 0.5: kind, n, B0, path = e1_adv.make(rng)
    else: n, B0, path = e2_deep.make(rng)
    if n != 4: return False
    B, C = alib.run_path(B0, path)
    sp, why = alib.select_spec(B, C)
    if sp is None or sp.type != 'wild': return False
    for s, Phi in alib.phis(sp):
        st = algn.State(sp.U, Phi); log = []
        def rec(I, depth):
            last = None
            while True:
                if not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I))): return
                bt = accelr.best_thick(st, I, 2)
                if bt is not None:
                    last = 'thick'
                    if bt[1] == 'pair':
                        _, _, x, y, (b1, h1, b2, h2, k) = bt; st.set_row(x, b1, h1); st.set_row(y, b2, h2)
                    else: st.move(bt[2], bt[3])
                    continue
                y = max(I, key=lambda i: st.H[i]); low = [i for i in I if i != y]
                rec(low, depth + 1)
                before = dict(H=[float(st.H[i]) for i in I], G=[[int(st.Gs[a][b]) for b in I] for a in I])
                f, j = accelr.reduce_top(st, y, low, {}, 8)
                after = dict(H=[float(st.H[i]) for i in I], G=[[int(st.Gs[a][b]) for b in I] for a in I])
                if last == 'episode' and depth == 0:
                    log.append(dict(B=B, s=str(s), I=I, top=y, firings=f, before=before, after=after))
                    return
                last = 'episode'
        rec(list(range(n)), 0)
        if log:
            print(json.dumps(log[0], default=str)); return True
    return False

for seed in range(0, 3000):
    try:
        if show(seed): print('seed', seed); break
    except Exception as ex: pass
