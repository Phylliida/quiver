"""E10: exact descents (mutation_acyclic.descent) at one order per Lambda(B) class, all 2n grid values s_1..s_2n (and
s_0=1), for the hard rank-5 cases c4, c9. Rule: an order is rejected rigorously once n+1 grid values give an outcome
impossible at a seed order (stuck; obtuse but non-triangular / disconnected; or a walk without certificate), because at
most n grid values are non-generic (Lemma transport(c)). usage: python3 e10_exact_hard.py 'u-tuple' CAP"""
import sys, json, time
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
import tp_classes
sys.argv = argv
import mutation_acyclic as M
u = json.loads(argv[1]); CAP = int(argv[2]); B = M.from_upper(u); n = len(B)
cls = tp_classes.classes(B); print('B', u, 'classes', len(cls), flush=True)
allrej = True
for o in cls:
    t0 = time.time(); od = M.ExactOrder(B, list(o))
    if od.type != 'wild': print(o, od.type); continue
    bad = 0; outs = []
    for s in od.grid():
        kind, G = M.descent(od, s, CAP, 10 ** 60)
        if kind == 'obtuse':
            cert = M.walk(od, G, s)
            if cert: outs.append('CERT'); break
            outs.append('obt-nocert'); bad += 1
        elif kind == 'stuck': outs.append('stuck'); bad += 1
        else: outs.append(kind)
        if bad >= n + 1: break
    rej = bad >= n + 1; allrej &= rej
    print(o, 'rejected' if rej else 'NOT rejected', outs, '%.1fs' % (time.time() - t0), flush=True)
print('ALL CLASSES REJECTED (=> not mutation-acyclic, modulo Theorem M)' if allrej else 'some class not rejected')
