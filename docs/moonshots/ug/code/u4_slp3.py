"""u4: SLP on rank-3 Lorentzian GCMs (entries <= 5), random starts of all causal types, random positive heights,
budgets B = H/h_min up to 2^40. Records crossings, macro-steps (A~1 runs compressed), log2 B, the causal type of z
and how many crossings occur with lambda_T spacelike (outside H^2). usage: u4_slp3.py OUT SEED N"""
import sys, json, random, math, itertools
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ug/code')
from slp import slp, macro_count

def gcm3(a, b, c): return [[2, -a, -b], [-a, 2, -c], [-b, -c, 2]]
def inv3(A):
    M = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(3)] for i, row in enumerate(A)]
    for c in range(3):
        piv = next(i for i in range(c, 3) if M[i][c] != 0); M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(3):
            if i != c: M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[c])]
    return [row[3:] for row in M]
def qf(Ai, v): return sum(v[i] * Ai[i][j] * v[j] for i in range(3) for j in range(3))

def task(seed):
    rng = random.Random(seed)
    while True:
        a, b, c = [rng.randint(0, 5) for _ in range(3)]
        if a * a + b * b + c * c + a * b * c > 4 and (a > 0) + (b > 0) + (c > 0) >= 2: break
    A = gcm3(a, b, c); Ai = inv3(A)
    M = rng.choice([3, 30, 300, 3000, 30000])
    p = [rng.randint(-M, M) for _ in range(3)]
    h = [Fr(rng.randint(1, 50), rng.randint(1, 50)) for _ in range(3)]
    hmin = min(h); X = rng.choice([5, 10, 20, 30, 40]); H = hmin * 2 ** X * Fr(rng.randint(50, 100), 100)
    N = qf(Ai, p)
    f = [-x for x in h]                       # f'-positions with g = h; f' timelike?
    Nf = qf(Ai, f)
    zf = sum(p[i] * Ai[i][j] * f[j] for i in range(3) for j in range(3))   # (z, f')
    typ = 'space' if N > 0 else ('light' if N == 0 else ('future' if zf < 0 else 'past'))
    res = slp(A, p, h, H, cap=200000)
    out_cross = 0
    for T in res['Ts']:
        lam = [f[i] + T * p[i] for i in range(3)]
        if qf(Ai, lam) >= 0: out_cross += 1
    return dict(seed=seed, ent=(a, b, c), M=M, typ=typ, ftime=bool(Nf < 0), X=X, kind=res['kind'],
                cross=len(res['seq']), macro=macro_count(res['seq'], A), out=out_cross,
                maxval=max(res['vals']) if res['vals'] else 0)

if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    from multiprocessing import Pool
    with Pool(48) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=8):
            fo.write(json.dumps(rec) + '\n')
