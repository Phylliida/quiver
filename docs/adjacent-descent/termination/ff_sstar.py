"""First-found rule on U1 at s* (counterexample A) and at rational truncations of s*."""
import sys; sys.path.insert(0, '.')
import tt, ff
from mpmath import mp, mpf, sqrt, floor, nstr
U1 = [[1,-3,3,-1],[0,1,0,-4],[0,0,1,-4],[0,0,0,1]]
def sstar():
    rho, lp, lm = tt.eigdata(U1); t = (3 - sqrt(5)) / 2
    return sqrt(-(lm[0] + t * lm[1]) / (lp[0] + t * lp[1]))
for dps in (40, 80, 160, 320):
    mp.dps = dps; s = sstar(); tr = []
    st, k, C = ff.ff_run(U1, s, dps, max_steps=5000, trace=tr)
    moves = sorted(set(m for m, h in tr))
    print('s* dps', dps, st, k, 'distinct moves used:', moves, ' first 3:', [m for m, h in tr[:3]])
for kdig in (5, 10, 20, 30, 40):
    res = []
    for dps in (60, 120, 240):
        mp.dps = 400; s = sstar(); q = floor(s * 10 ** kdig)
        mp.dps = dps; sv = mpf(int(q)) / mpf(10) ** kdig
        st, k, C = ff.ff_run(U1, sv, dps, max_steps=5000); res.append((st, k))
    print('truncation', kdig, 'digits:', res)
