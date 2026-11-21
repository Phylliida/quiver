import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
from mpmath import mp, mpf
def lam(U, dps=90):
    p1, e1 = core.psi_float(U, '1', dps); p2, e2 = core.psi_float(U, '2', dps)
    if p1 is None or p2 is None: return None
    mp.dps = dps
    lp = [(2 * b - a) / 3 for a, b in zip(p1, p2)]; lm = [a - l for a, l in zip(p1, lp)]
    return lp, lm
def run_at(U, lp, lm, s, D, cap, tail=0):
    mp.dps = D + 30; sv = mpf(s)
    psi = [int(mp.nint((sv * a + b / sv) * mpf(10) ** D)) for a, b in zip(lp, lm)]
    return core.run(U, psi, D, cap=cap, tail=tail)
