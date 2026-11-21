"""For CAP runs: run at D=60 and D=120 with a large cap; report status, steps and the tail pattern."""
import sys, collections
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
for line in open(sys.argv[1]):
    U = eval(line); res = []
    for D in (60, 120):
        psi, _ = core.psi_fixed(U, 'alg', D)
        i = core.run(U, psi, D, cap=int(sys.argv[2]), tail=300)
        ms = collections.Counter((m[0], m[1], m[2], m[3]) for m in i['moves'])
        res.append((i['status'], i['steps'], ms.most_common(2), '%.3e' % (min(i['h']) / 10 ** D)))
    print(U, res, flush=True)
