import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, nstr
from fractions import Fraction
U = eval(sys.argv[1]); q = Fraction(sys.argv[2]); n = len(U)
traces = {}
for dps in (60, 120):
    mp.dps = dps; ed = tt.eigdata(U); phi = tt.beacon(ed, mpf(q.numerator) / q.denominator)
    tr = []; r = tt.descent(U, phi, max_steps=100, trace=tr); traces[dps] = tr
    print(dps, r[0], r[2])
for k, (a, b) in enumerate(zip(traces[60], traces[120])):
    if a[0][1:] != b[0][1:]:
        print('first divergence at step', k, 'dps60 move', a[0][1:], 'dec', nstr(a[0][0], 20), '| dps120 move', b[0][1:], 'dec', nstr(b[0][0], 20))
        break
# re-run dps 120 to that step and list all admissible moves with decreases
mp.dps = 120; ed = tt.eigdata(U); phi = tt.beacon(ed, mpf(q.numerator) / q.denominator)
ht = lambda v: sum(phi[i] * v[i] for i in range(n))
G = [[int(i == j) for j in range(n)] for i in range(n)]; G = [[-x for x in v] if ht(v) < 0 else v for v in G]
for st in range(k + 1):
    Gm = [[tt.chi(U, G[a], G[b]) for b in range(n)] for a in range(n)]; R = tt.prec_matrix(Gm); h = [ht(v) for v in G]
    mv = tt.moves(Gm, h, R, mpf(10) ** (-80))
    if st == k:
        for m in sorted(mv, key=lambda t: -t[0]): print('   move', m[1:], 'decrease', nstr(m[0], 40))
        break
    G = tt.apply_move(G, Gm, R, max(mv, key=lambda t: t[0]), ht)
