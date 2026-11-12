"""Independent re-check of the c9 / c4 NO verdicts (R2 / n+1 rule): own Lambda(B), own spectral data, own descent
in 120-digit arithmetic with decision margins; outcomes at 11 values theta = rho^{2j/11}-ish rationals and 10 random
rationals per class."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
mp.mp.dps = 120
rng = random.Random(5)
cases = {'c9': (-2, 1, 0, -1, 1, 2, -1, 2, 1, 1), 'c4': tuple(int(x) for x in sys.argv[1].split(',')) if len(sys.argv) > 1 else None}
for name, u in cases.items():
    if u is None: continue
    n = 5; B = from_upper(u, n); cls = Lambda_classes(B)
    print(name, u, 'classes', len(cls), flush=True)
    for lam in cls:
        U = companion(B, lam); sp = Spec(U)
        if sp.type != 'wild': print('  ', lam, sp.type); continue
        thetas = [Fraction(int(mp.floor(sp.rho ** (mp.mpf(2 * j) / 11) * 1000)), 1000) for j in range(1, 11)]
        thetas += [Fraction(rng.randint(1, 4000), rng.randint(1, 400)) for _ in range(10)]
        outs = []; minmarg = 1
        for th in thetas:
            d = descent(U, sp.phi(mp.mpf(th.numerator) / th.denominator), N_cap=3000)
            k = d['kind']
            if k == 'obtuse': k = 'tri' if triangular_obtuse(U, d['G']) is not None else 'nontri'
            outs.append(k)
            if k == 'stuck': minmarg = min(minmarg, float(d['margin']))
        from collections import Counter
        print('  ', lam, dict(Counter(outs)), 'min margin over stuck runs %.1e' % minmarg, flush=True)
