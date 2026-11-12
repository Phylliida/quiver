"""Theorem L check: B_k: b01=k+2, b02=-k, b12=2 (k even). Steps of the greedy descent at the three rotations of
(0,1,2) (all of Lambda(B)), at s = rho^{j/7} (j=1..6) and also s<1; check obtuse/triangular and m=0 certificate."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
mp.mp.dps = 60
for k in [2, 4, 6, 10, 20, 40, 80]:
    B = [[0, k + 2, -k], [-(k + 2), 0, 2], [k, -2, 0]]
    cl = Lambda_classes(B)
    line = []
    for sig in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        U = companion(B, sig); sp = Spec(U); c = coxeter(U)
        assert sp.type == 'wild'
        res = []
        for j in list(range(1, 7)) + [-1, -3]:
            s = sp.rho ** (mp.mpf(j) / 7); th = s * s
            d = descent(U, sp.phi(th))
            pi = triangular_obtuse(U, d['G']) if d['kind'] == 'obtuse' else None
            cert0 = certify_m(U, c, d['G'], 0) if pi is not None else None
            res.append('%d%s%s' % (d['steps'], '' if d['kind'] == 'obtuse' else d['kind'][0], '' if pi is not None else 'N') + ('*' if cert0 else ''))
        line.append('%s: %s' % (sig, ' '.join(res)))
    print('k=%d beta=%d classes=%d | ' % (k, k + 2, len(cl)) + ' | '.join(line), flush=True)
print('(* = certificate at m=0 in the descent chamber; N = not triangular; j=1..6 then j=-1,-3)')
