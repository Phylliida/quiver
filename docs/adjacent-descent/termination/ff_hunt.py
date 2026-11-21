"""Adversarial hunt for non-termination of the FIRST-FOUND adjacent descent (the user's rule).
usage: ff_hunt.py mode n count seed w
modes: random | markov (planted Markov block, entries +-2, product 8, random position) |
       pair (planted |U_{p,p+1}| in 3..5) | nearpair (rational s close to a pair-special s* of a start pair).
s values: the user's default algebraic s = 2^(1/(2(n+1))) and six rationals (Sage normalization).
Only U with a strictly dominant real eigenvalue and NON-Lorentzian signature (Prop. 1.1 covers the rest).
Each run at dps 60 and 120; suspects (different outcome, or timeout) are rerun at 240 and printed."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt, ff
from mpmath import mp, mpf, sqrt
from fractions import Fraction
mode, n, count, seed, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
RAT = ['28/25', '77/100', '161/100', '137/100', '613/1000', '291/100']
CAP = 4000
tally = {}; maxst = {}; ntested = 0
def sval(s, dps):
    mp.dps = dps
    if s == 'alg': return ff.default_s(n)
    if isinstance(s, Fraction): return mpf(s.numerator) / s.denominator
    return ff.rat(s)
def lorentzian(U, rho):
    p, q, z = tt.signature(U)
    return z == 0 and ((rho > 0 and q == 1) or (rho < 0 and p == 1))
def sstars(U, ed):
    """real s>0 with psi_s(e_i) = +-mu psi_s(e_{i+1}) for start pairs with |U_{i,i+1}| >= 3."""
    rho, lp, lm = ed; out = []
    for i in range(n - 1):
        a = abs(U[i][i + 1])
        if a < 3: continue
        sg = 1 if U[i][i + 1] > 0 else -1
        for mu in ((a + sqrt(a * a - 4)) / 2, (a - sqrt(a * a - 4)) / 2):
            num = -(lm[i] - sg * mu * lm[i + 1]); den = lp[i] - sg * mu * lp[i + 1]
            if den != 0 and num / den > 0: out.append(sqrt(num / den))
    return out
for t in range(count):
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-w, w)
    p = rng.randrange(n - 2) if n > 2 else 0
    if mode == 'markov':
        a, b = rng.choice([2, -2]), rng.choice([2, -2]); U[p][p + 1], U[p][p + 2], U[p + 1][p + 2] = a, b, 8 // (a * b)
    if mode in ('pair', 'nearpair'):
        U[p][p + 1] = rng.choice([3, -3, 4, -4, 5, -5])
    mp.dps = 60; ed60 = tt.eigdata(U)
    if ed60 is None or lorentzian(U, ed60[0]): continue
    mp.dps = 120; ed120 = tt.eigdata(U)
    if ed120 is None: continue
    svals = ['alg'] + RAT
    if mode == 'nearpair':
        mp.dps = 60; ss = sstars(U, ed60)
        if not ss: continue
        svals = []
        for x in ss:
            for k in (2, 4, 6):
                q = Fraction(int(x * 10 ** k + mpf(1) / 2), 10 ** k)
                if q > 0: svals.append(q)
    ntested += 1
    for s in svals:
        r1 = ff.ff_run(U, sval(s, 60), 60, CAP, ed=ed60); r1 = (r1[0], r1[1])
        r2 = ff.ff_run(U, sval(s, 120), 120, CAP, ed=ed120); r2 = (r2[0], r2[1])
        key = (r1[0], 'same' if r1 == r2 else 'DIFF'); tally[key] = tally.get(key, 0) + 1
        maxst[r1[0]] = max(maxst.get(r1[0], 0), r1[1])
        if r1 != r2 or r1[0] == 'timeout':
            mp.dps = 240; ed240 = tt.eigdata(U)
            r3 = ff.ff_run(U, sval(s, 240), 240, CAP, ed=ed240)[:2]
            print('SUSPECT', mode, U, str(s), r1, r2, r3, flush=True)
print(mode, n, 'w', w, 'seed', seed, 'U tested', ntested, 'tally', tally, 'max steps', maxst, flush=True)
