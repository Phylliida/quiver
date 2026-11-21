"""Adversarial search for non-termination of the GREEDY adjacent descent at rational s (Sage normalization).
modes: random | markov (planted Markov block in the triple-Euclid regime) | pair (planted |U_ij|>=3).
Runs at dps 60 and 120 (240 for suspects); flags timeouts and precision-dependent step counts."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf
from fractions import Fraction
mode, n, count, seed, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
SS = [Fraction(28, 25), Fraction(77, 100), Fraction(161, 100), Fraction(137, 100), Fraction(613, 1000), Fraction(291, 100)]
tally = {}; maxst = {}
def run(U, s, dps, cap=20000):
    mp.dps = dps; ed = tt.eigdata(U)
    if ed is None: return None
    r = tt.descent(U, tt.beacon(ed, mpf(s.numerator) / s.denominator), max_steps=cap)
    return (r[0], r[2])
def triple_ok(U, s, p):
    mp.dps = 40; ed = tt.eigdata(U)
    if ed is None: return False
    phi = tt.beacon(ed, mpf(s.numerator) / s.denominator); e = [1 if phi[p + j] > 0 else -1 for j in range(3)]
    if any(e[j] * e[k] * U[p + j][p + k] != 2 for j, k in ((0, 1), (0, 2), (1, 2))): return False
    h = [abs(phi[p + j]) for j in range(3)]
    return h[1] > h[0] and h[1] > h[2] and h[0] + h[2] > h[1]
for t in range(count):
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-w, w)
    p = rng.randrange(n - 2)
    if mode == 'markov':
        a, b = rng.choice([2, -2]), rng.choice([2, -2]); U[p][p + 1], U[p][p + 2], U[p + 1][p + 2] = a, b, 8 // (a * b)
    if mode == 'pair':
        U[p][p + 1] = rng.choice([3, -3, 4, -4, 5, -5])
    for s in SS:
        if mode == 'markov' and not triple_ok(U, s, p): continue
        r1 = run(U, s, 60)
        if r1 is None: break
        r2 = run(U, s, 120)
        key = (r1[0], 'same' if r1 == r2 else 'DIFF'); tally[key] = tally.get(key, 0) + 1
        maxst[r1[0]] = max(maxst.get(r1[0], 0), r1[1])
        if r1 != r2 or r1[0] == 'timeout':
            r3 = run(U, s, 240); print('SUSPECT', mode, U, str(s), r1, r2, r3, flush=True)
print(mode, n, 'tally', tally, 'max steps', maxst, flush=True)
