"""u3: rank-3 Lorentzian, start positions p with spacelike z (p^T adj(A) p of sign making (z,z) > 0) and large
|z|; adversarial strategies try to keep fired values small ('min' = fire least positive). Count firings until
max|p| exceeds K*max|p0| (K = 64), i.e. how long values can stay at the scale of the start.
Exact integers. usage: u3_spacelike.py OUT"""
import sys, json, itertools, random, math
from fractions import Fraction

def fire(p, i, A):
    v = p[i]; return [p[k] - v * A[i][k] for k in range(3)]
def gcm3(a, b, c): return [[2, -a, -b], [-a, 2, -c], [-b, -c, 2]]
def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
def adj3(A):
    C = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            m = [[A[r][c] for c in range(3) if c != j] for r in range(3) if r != i]
            C[j][i] = (-1) ** (i + j) * (m[0][0] * m[1][1] - m[0][1] * m[1][0])
    return C
def norm(p, A):   # (z,z) = p^T A^{-1} p
    d = det3(A); C = adj3(A)
    return Fraction(sum(p[i] * C[i][j] * p[j] for i in range(3) for j in range(3)), d)

def play(A, p, strat, K, rng, cap=200000):
    m0 = max(abs(x) for x in p); t = 0; vals = []
    while t < cap:
        pos = [i for i in range(3) if p[i] > 0]
        if not pos: return t, 'end', vals
        if strat == 'min': i = min(pos, key=lambda k: p[k])
        elif strat == 'max': i = max(pos, key=lambda k: p[k])
        else: i = rng.choice(pos)
        vals.append(p[i]); p = fire(p, i, A); t += 1
        if max(abs(x) for x in p) > K * m0: return t, 'grew', vals
    return t, 'cap', vals

if __name__ == '__main__':
    out = open(sys.argv[1], 'w'); rng = random.Random(3)
    for a, b, c in [(1, 1, 2), (0, 1, 2), (1, 2, 2), (2, 2, 2), (1, 1, 3), (0, 1, 3), (1, 3, 3), (3, 3, 3), (0, 2, 2),
                    (1, 2, 3), (2, 2, 3)]:
        A = gcm3(a, b, c); worst = {}
        for M in [10, 100, 1000, 10000, 100000]:
            wt = 0; nsp = 0
            for trial in range(300):
                p = [rng.randint(-M, M) for _ in range(3)]
                if norm(p, A) <= 0: continue
                nsp += 1
                for strat in ['min', 'max', 'rand']:
                    t, kind, vals = play(A, list(p), strat, 64, rng)
                    wt = max(wt, t)
                    if kind == 'cap': out.write(json.dumps(dict(ent=(a, b, c), p=p, strat=strat, kind=kind)) + '\n')
            worst[M] = (wt, nsp)
        print((a, b, c), 'max firings until max|p| x64, by M=|p0| scale:', worst, flush=True)
