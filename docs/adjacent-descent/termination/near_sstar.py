"""Greedy adjacent descent on U1 at rational s = N/10^k close to s* (Sage normalization): step counts vs k,
at dps 60/120/240."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, nstr
from fractions import Fraction
U = [[1, -3, 3, -1], [0, 1, 0, -4], [0, 0, 1, -4], [0, 0, 0, 1]]
digits = '601546104996343285049970827659'          # s* = 0.6015461049963432850499708276...
for k in range(1, 30, 4):
    q = Fraction(int(digits[:k]), 10 ** k)
    row = []
    for dps in (60, 120, 240):
        mp.dps = dps; ed = tt.eigdata(U); s = mpf(q.numerator) / q.denominator
        r = tt.descent(U, tt.beacon(ed, s), max_steps=5000)
        row.append((r[0], r[2]))
    print('k', k, 's =', q, row, flush=True)
