import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf
from fractions import Fraction
n, count, seed, w = 6, 600, 6005, 2
rng = random.Random(seed)
SS = [Fraction(28, 25), Fraction(77, 100), Fraction(161, 100), Fraction(137, 100), Fraction(613, 1000), Fraction(291, 100)]
for t in range(count):
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-w, w)
    p = rng.randrange(n - 2)
    mp.dps = 60; ed = tt.eigdata(U)
    if ed is None: continue
    for s in SS:
        r = tt.descent(U, tt.beacon(ed, mpf(s.numerator) / s.denominator), max_steps=20000)
        if r[2] > 300:
            out = [r[2]]
            for dps in (120, 240):
                mp.dps = dps; e2 = tt.eigdata(U); out.append(tt.descent(U, tt.beacon(e2, mpf(s.numerator) / s.denominator), max_steps=20000)[2])
            print('LONG', U, str(s), out, 'rho', mp.nstr(ed[0], 10), 'sig', tt.signature(U), flush=True)
            mp.dps = 60
