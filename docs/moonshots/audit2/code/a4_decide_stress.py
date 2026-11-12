"""Stress test of select/code/decide_select.py (code under test) on YES inputs built by mutation, n = 5..10,
and an exact independent cross-check of its O^+ / O^- against the stable frames W_inf, W'_inf (alib2, exact).
A NO answer on these inputs would be a wrong answer.
Mode 'no': random quivers, compare decide_select with mutation_acyclic.decide (reference) where both finish.
Usage: python a4_decide_stress.py yes n trials maxlen seed timeout
       python a4_decide_stress.py no  n trials wmax seed timeout
"""
import sys, random, json, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from alib2 import *
import alib2
import select_lib as SL
from decide_select import decide_select
import mutation_acyclic as M

class TO(Exception): pass
def _h(*a): raise TO()

def timed(f, T):
    signal.signal(signal.SIGALRM, _h); signal.alarm(int(T)); t0 = time.time()
    try: r = f(); ok = True
    except TO: r = None; ok = False
    finally: signal.alarm(0)
    return r, round(time.time() - t0, 3), ok

def stable(B0, s, sign, rounds=16):
    n = len(B0); U0 = companion(B0, tuple(range(n))); Phi = coxeter(U0); Phii = inv_int(Phi)
    Ws = []; Pm = eye(n)
    for m in range(rounds + 1):
        path = (list(range(n)) if sign > 0 else list(range(n - 1, -1, -1))) * m + s
        B, C = [r[:] for r in B0], eye(n)
        for k in path: B, C = mutate_ext(B, C, k)
        Ws.append(mat_mul(Pm, C)); Pm = mat_mul(Phii if sign > 0 else Phi, Pm)
    return Ws[-1] if Ws[-1] == Ws[-2] == Ws[-3] else None

if __name__ == '__main__':
    mode = sys.argv[1]; n, trials, par, seed, TT = map(int, sys.argv[2:7]); rnd = random.Random(seed); agg = {}
    for tr in range(trials):
        if mode == 'yes':
            B0 = random_acyclic(n, rnd, weights=(0, 0, 1, 1, 2, 3))
            s = [rnd.randrange(n) for _ in range(rnd.randint(2, par))]
            B = [r[:] for r in B0]
            for k in s: B = mutate(B, k)
            if not is_connected(B) or is_acyclic(B): continue
            r = dict(u=upper(B), B0=upper(B0), s=s)
            res, t, ok = timed(lambda: decide_select(B), TT)
            r['t'] = t; r['ans'] = res[0] if ok else 'TO'
            if ok: r['why'] = res[1][0][0][:60] if res[1] else ''
            # exact cross-check of the Perron orientations with the stable frames
            sel, t2, ok2 = timed(lambda: SL.select(B), TT)
            if ok2 and sel.get('type') == 'wild':
                Wp, Wm = stable(B0, s, +1), stable(B0, s, -1)
                if Wp is not None and Wm is not None:
                    Op = seed_orientation(B0, Wp)[0]; Om = seed_orientation(B0, Wm)[0]
                    r['Oplus_match'] = sel['+'].get('O') == Op; r['Ominus_match'] = sel['-'].get('O') == Om
                    r['sel_status'] = (sel['+']['status'], sel['-']['status'])
                else: r['nostable'] = True
            elif ok2: r['sel_type'] = sel.get('type')
        else:
            while True:
                B = [[0] * n for _ in range(n)]
                for i in range(n):
                    for j in range(i + 1, n):
                        if rnd.random() < 0.7: v = rnd.randint(-par, par); B[i][j] = v; B[j][i] = -v
                if is_connected(B) and not is_acyclic(B): break
            r = dict(u=upper(B))
            res, t, ok = timed(lambda: decide_select(B), TT); r['ans'] = res[0] if ok else 'TO'; r['t'] = t
            if ok: r['why'] = res[1][0][0][:60] if res[1] else ''
            ref, t2, ok2 = timed(lambda: M.decide(B), TT); r['ref'] = ref.answer if ok2 and ref else 'TO'; r['t_ref'] = t2
            if r['ans'] in ('YES', 'NO') and r['ref'] in ('YES', 'NO'): r['agree'] = r['ans'] == r['ref']
        print(json.dumps(r, default=str), flush=True)
        for k in ('ans', 'Oplus_match', 'Ominus_match', 'sel_status', 'nostable', 'sel_type', 'agree', 'ref'):
            if k in r: kk = '%s=%s' % (k, r[k]); agg[kk] = agg.get(kk, 0) + 1
        if 'why' in r and r.get('ans') == 'NO': kk = 'NOwhy=' + r['why'][:25]; agg[kk] = agg.get(kk, 0) + 1
    print('AGG', json.dumps(agg, sort_keys=True))
