"""T5: provable per-input caps on NO inputs: for every class of Lambda(B) and every grid value s_j, cap_j = max over the
candidate reflection classes [Q] of N(Q, sigma, s_j^2) (caps.py); run the exact descent with cap_j and classify.
Rejection rule: >= n+1 of the 2n+1 grid values give stuck / zero / obtuse non-triangular / cap exceeded / obtuse
triangular with G(sigma) empty  =>  sigma is not a seed order of any candidate pattern at a delta-good grid point.
usage: python3 t5_nocaps.py u1,u2,...  [hardcap]"""
import sys, time
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code')
import wdecide, caps, candidates as CA
sys.argv = argv
import mutation_acyclic as M
import mpmath as mp
from gset import ExactG
mp.mp.dps = 50

def run(u, hard=2 * 10 ** 6, verbose=True):
    B = M.from_upper(u); n = len(B); t0 = time.time()
    cls = wdecide.class_data(B)
    if not cls: return 'NO-lam', {}
    od0 = M.ExactOrder(B, cls[0])
    if od0.type != 'wild': return 'type-' + od0.type, {}
    cand = CA.candidates(od0.f); rc = CA.reflection_classes(cand)
    QAs = [caps.QAxis(M.from_upper(r)) for r in rc]
    info = dict(ncand=len(cand), nrefl=len(rc), t_cand=round(time.time() - t0, 2), classes=[])
    if not rc: return 'NO-cox', info
    allrej = True
    for o in cls:
        od = M.ExactOrder(B, o); eg = ExactG(od); Gne = eg.nonempty(); bad = 0; rows = []
        for s in od.grid():
            th = s * s
            cap = max(caps.cap_for(od, QA, th)[0] for QA in QAs)
            capi = int(mp.floor(cap)) if cap < hard else hard
            t1 = time.time(); kind, G = M.descent(od, s, max(capi, 0) + 1, 10 ** 200)
            tri = kind == 'obtuse' and M.acyclic_from_gamma(od.U, G) is not None
            if kind == 'cap' and cap >= hard: out = 'hardcap'
            elif kind == 'cap': out = 'exceeded'
            elif kind in ('stuck', 'zero'): out = kind
            elif not tri: out = 'nontri'
            else: out = 'tri' + ('' if Gne else '-noG')
            if out in ('stuck', 'zero', 'nontri', 'exceeded', 'tri-noG'): bad += 1
            rows.append((float(s), int(cap) if cap < 10 ** 15 else float(cap), out, round(time.time() - t1, 2)))
        rej = bad >= n + 1
        allrej &= rej
        info['classes'].append(dict(order=o, G=Gne, bad=bad, rej=rej, rows=rows))
        if verbose: print(o, 'G', Gne, 'bad', bad, 'REJECT' if rej else 'open', rows, flush=True)
    info['sec'] = round(time.time() - t0, 1)
    return ('NO-rule' if allrej else 'OPEN'), info

if __name__ == '__main__':
    u = tuple(int(x) for x in sys.argv[1].split(','))
    hard = int(sys.argv[2]) if len(sys.argv) > 2 else 2 * 10 ** 6
    a, info = run(u, hard)
    print(a, {k: v for k, v in info.items() if k != 'classes'})
