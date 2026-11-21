"""Greedy adjacent descent on fixed structured U over a grid of rational s (Sage normalization), dps 60 vs 120."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf
from fractions import Fraction
U = eval(sys.argv[1]); N = int(sys.argv[2])
grid = [Fraction(k, 60) for k in range(3, 3 + N)]
eds = {}
for dps in (60, 120):
    mp.dps = dps; eds[dps] = tt.eigdata(U)
tally = {}; worst = (0, None)
for q in grid:
    out = []
    for dps in (60, 120):
        mp.dps = dps
        r = tt.descent(U, tt.beacon(eds[dps], mpf(q.numerator) / q.denominator), max_steps=20000)
        out.append((r[0], r[2]))
    key = (out[0][0], 'same' if out[0] == out[1] else 'DIFF'); tally[key] = tally.get(key, 0) + 1
    if out[1][1] > worst[0]: worst = (out[1][1], str(q))
    if out[0] != out[1]: print('DIFF', str(q), out, flush=True)
print(U, 'tally', tally, 'max steps (at s)', worst, flush=True)
