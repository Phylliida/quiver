"""E8: hard rank-5 inputs (tools/data/cases_r5.jsonl): descents at one order per Lambda(B) class, greedy vs accelerated,
cap 4000; signature of sym(U)."""
import sys, json, time
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
import tp_classes
sys.argv = argv
import dlib, acc
import mutation_acyclic as M
mp = dlib.mp; mp.mp.dps = 50
CAP = int(argv[1]) if len(argv) > 1 else 4000
for line in open('/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/cases_r5.jsonl'):
    u = json.loads(line); B = M.from_upper(u); t0 = time.time()
    cls = tp_classes.classes(B); out = []
    for o in cls:
        sp = dlib.Spec(B, list(o))
        if sp.type != 'wild': out.append((sp.type,)); continue
        neg = sum(1 for x in mp.eigsy(mp.matrix(M.sym(sp.U)), eigvals_only=True) if x < 0)
        res = []
        for s in sp.grid[1:4]:
            Phi = sp.phi(s)
            st, G, H = dlib.descent_f(sp.U, Phi, N_cap=CAP, E_cap=10 ** 40)
            a = {}; ka, Ga, Ha = acc.acc_descent(sp.U, Phi, N_cap=CAP, stats=a)
            m = dlib.certify_small(sp.od, G, 3) if st['kind'] == 'obtuse' and dlib.analyse_end(sp.U, G)['tri'] else None
            res.append('%s%d/%s%d%s' % (st['kind'][0], st['steps'], ka[0], a['iterations'], '' if m is None else '*m%d' % m))
        out.append((neg, ' '.join(res)))
    print(u, 'classes', len(cls), '%.1fs' % (time.time() - t0), out, flush=True)
