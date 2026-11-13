"""ACCEL-R: recursive thick/thin accelerated descent (float exploration).

ACCEL-R(I) on a set I of row indices: repeat { if I obtuse: return; if a positive pair in I has a thick macro-move:
do the best; else: y = top (max height) of I; ACCEL-R(I - {y}); reduce y modulo the reflection group of I - {y}
(now obtuse = its canonical simple system) by simple reflections with positive pairing, compressing periodic
stretches (fixed reflectors, quadratic orbit) by jumps; stop before a case-2 move }.
Stats record, per top reduction ("episode"), the number of single firings, jumps and X = log2(h(y)/h_min)."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import mutation_acyclic as M
import mpmath as mp
import algn

def best_thick(st, I, thr):
    best = None
    for a in range(len(I)):
        for b in range(a + 1, len(I)):
            i, j = I[a], I[b]
            if st.Gs[i][j] <= 0: continue
            big, small = (i, j) if st.H[i] >= st.H[j] else (j, i)
            al = st.Gs[i][j]
            if al == 2 and st.H[big] < 2 * st.H[small]:
                b1, h1, b2, h2, k = algn.pair_reduction(st, small, big)
                cand = (st.H[small] * st.H[big] / (h1 * h2), 'pair', small, big, (b1, h1, b2, h2, k))
            else:
                hv = st.H[big] - al * st.H[small]
                if abs(hv) >= st.H[big]: continue
                cand = (st.H[big] / abs(hv), 'move', big, small)
            if best is None or cand[0] > best[0]: best = cand
    return best if best is not None and best[0] >= thr else None

def reduce_top(st, y, low, stats, P_max):
    """numbers game for row y on the obtuse set low; jumps on periodic stretches. returns (firings, jumps)."""
    fir = 0; jumps = 0; hist = []
    while True:
        cand = [s for s in low if st.Gs[y][s] > 0]
        if not cand: break
        s = min(cand, key=lambda x: st.H[x])
        hv = st.H[y] - st.Gs[y][s] * st.H[s]
        if hv <= 0: break                      # case 2: leave it to the main loop (thick)
        st.move(y, s); fir += 1; hist.append(s)
        for p in range(1, P_max + 1):
            if len(hist) >= 2 * p and hist[-p:] == hist[-2 * p:-p]:
                me = algn.single_vector_jump(st, y, hist[-p:])
                if me: jumps += 1; hist = []
                break
    return fir, jumps

def accel_r(U, Phi, c=0.5, P_max=None):
    st = algn.State(U, Phi); n = st.n; thr = 1 / (1 - mp.mpf(c)); P_max = P_max or 2 * n
    stats = dict(thick=0, firings=0, jumps=0, episodes=[], calls=0)
    def rec(I, depth):
        stats['calls'] += 1
        while True:
            if not any(st.Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I))): return
            bt = best_thick(st, I, thr)
            if bt is not None:
                stats['thick'] += 1
                if bt[1] == 'pair':
                    _, _, x, y, (b1, h1, b2, h2, k) = bt; st.set_row(x, b1, h1); st.set_row(y, b2, h2)
                else: st.move(bt[2], bt[3])
                continue
            y = max(I, key=lambda i: st.H[i]); low = [i for i in I if i != y]
            rec(low, depth + 1)
            hmin = min(st.H[i] for i in low)
            X = float(mp.log(st.H[y] / hmin, 2))
            f, j = reduce_top(st, y, low, stats, P_max)
            stats['firings'] += f; stats['jumps'] += j
            stats['episodes'].append((len(I), f, j, round(X, 1)))
            # if nothing happened (case 2 pending) the next loop iteration finds a thick move
    rec(list(range(n)), 0)
    stats['G'] = st.G; stats['H'] = st.H; stats['kind'] = 'obtuse'
    stats['it'] = stats['thick'] + sum(e[1] for e in stats['episodes']) - sum(0 for e in stats['episodes']) 
    return stats
