"""Re-run every SUSPECT with a tie-robust greedy rule (among moves whose decrease is within 10^(-dps/2)
of the maximum, take the first in (a,b,kind) order) at dps 80 and 160; count near-ties encountered."""
import sys, re, ast, glob
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf
from fractions import Fraction
def run(U, s, dps, cap=20000):
    mp.dps = dps; ed = tt.eigdata(U); n = len(U)
    phi = tt.beacon(ed, mpf(s.numerator) / s.denominator)
    ht = lambda v: sum(phi[k] * v[k] for k in range(n) if v[k])
    G = [[int(i == j) for j in range(n)] for i in range(n)]; G = [[-x for x in v] if ht(v) < 0 else v for v in G]
    tol = mpf(10) ** (-(dps * 2) // 3); ties = 0
    for st in range(cap):
        Gm = [[tt.chi(U, G[a], G[b]) for b in range(n)] for a in range(n)]
        R = tt.prec_matrix(Gm); h = [ht(v) for v in G]; mv = tt.moves(Gm, h, R, tol)
        if not mv: return ('obtuse' if all(Gm[a][b] <= 0 for a in range(n) for b in range(a + 1, n)) else 'stall'), st, ties
        top = max(m[0] for m in mv); near = [m for m in mv if top - m[0] <= top * mpf(10) ** (-dps // 2)]
        ties += len(near) > 1
        G = tt.apply_move(G, Gm, R, near[0], ht)
    return 'timeout', cap, ties
seen = set(); out = {}
for f in glob.glob('big/*.log') + glob.glob('gh_*.log'):
    for line in open(f):
        if not line.startswith('SUSPECT'): continue
        m = re.match(r"SUSPECT (\w+) (\[\[.*?\]\]) (\S+) ", line)
        U = ast.literal_eval(m.group(2)); s = Fraction(m.group(3)); key = (str(U), str(s))
        if key in seen: continue
        seen.add(key)
        a = run(U, s, 80); b = run(U, s, 160)
        tag = 'AGREE' if a[:2] == b[:2] else 'DISAGREE'
        out[tag] = out.get(tag, 0) + 1
        print(tag, a, b, str(s), flush=True)
print(out)
