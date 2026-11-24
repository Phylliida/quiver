"""Exact data for the pure Vieta cascade of the frame (3,-3,-3): rational psi from the depth-N cone (centroid),
first-found replay at high precision (steps until stall, vs N), and the pair-rule diagnostics."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
from mpmath import mp, mpf
import itin_lp as I, ff, pair_check as PC
U = [[1,3,-3],[0,1,-3],[0,0,1]]
for N in (4, 6, 8, 10):
    cons, made, C = I.build(U, [0]*N)
    p, strict = I.cone(cons)
    mp.dps = 1500
    psi = [mpf(t) for t in p]
    out = ff.run([[1,0,0],[0,1,0],[0,0,1]], psi, U, cap=200)
    fa, fb, mn, st = PC.diag([[1,0,0],[0,1,0],[0,0,1]], psi, U, 200)
    print('N=%d strict=%s  first-found: %s after %d steps;  pair rule: (a) first D<=0 at %s, (b) one-reflection at %s, (c) min D/(hx hy) = %s'
          % (N, strict, out[0], out[1], fa, fb, mp.nstr(mn, 6)), flush=True)
print('psi(N=10) =', p)
