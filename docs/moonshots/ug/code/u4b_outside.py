"""u4b: recount SLP crossings with lambda_T STRICTLY spacelike (outside the closed disk) on the u4 instances that
had out > 0, f' timelike; check the claim that all such crossings are walls through one common point v (an
ultra-ideal vertex: the walls' roots are orthogonal to one spacelike vector), i.e. the roots crossed outside span
a 2-dimensional space. usage: u4b_outside.py OUT"""
import sys, json, random
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ug/code')
import u4_slp3 as U
from slp import slp, fire_vec

def roots_of_play(A, seq):
    """root crossed at each step: beta_t = s_{i1}...s_{i_{t-1}} alpha_{i_t} (coordinates in the alpha basis)."""
    r = len(A); M = [[int(a == b) for b in range(r)] for a in range(r)]    # columns: images of alpha_j
    out = []
    for i in seq:
        out.append([M[a][i] for a in range(r)])
        # M <- M s_i : column j of s_i alpha_j = alpha_j - A_ij alpha_i
        newcol = {}
        for j in range(r):
            newcol[j] = [M[a][j] - A[i][j] * M[a][i] for a in range(r)]
        for j in range(r):
            for a in range(r): M[a][j] = newcol[j][a]
    return out

def rank(vecs):
    import sympy
    return sympy.Matrix(vecs).rank() if vecs else 0

def task(rec):
    seed = rec['seed']; rng = random.Random(seed)
    while True:
        a, b, c = [rng.randint(0, 5) for _ in range(3)]
        if a * a + b * b + c * c + a * b * c > 4 and (a > 0) + (b > 0) + (c > 0) >= 2: break
    A = U.gcm3(a, b, c); Ai = U.inv3(A)
    M = rng.choice([3, 30, 300, 3000, 30000])
    p = [rng.randint(-M, M) for _ in range(3)]
    h = [Fr(rng.randint(1, 50), rng.randint(1, 50)) for _ in range(3)]
    hmin = min(h); X = rng.choice([5, 10, 20, 30, 40]); H = hmin * 2 ** X * Fr(rng.randint(50, 100), 100)
    res = slp(A, p, h, H, cap=200000); f = [-x for x in h]
    outs = [t for t, T in enumerate(res['Ts']) if U.qf(Ai, [f[k] + T * p[k] for k in range(3)]) > 0]
    zero = [t for t, T in enumerate(res['Ts']) if U.qf(Ai, [f[k] + T * p[k] for k in range(3)]) == 0]
    roots = roots_of_play(A, res['seq'])
    rk = rank([roots[t] for t in outs[:50]])
    return dict(seed=seed, ent=(a, b, c), typ=rec['typ'], ftime=rec['ftime'], strict_out=len(outs), zero=len(zero),
                rank_out=rk, cross=len(res['seq']))

if __name__ == '__main__':
    R = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/docs/moonshots/ug/out/u4_slp3.jsonl')]
    S = [r for r in R if r['out'] > 0 and r['ftime']]
    from multiprocessing import Pool
    with Pool(48) as pool, open(sys.argv[1], 'w') as fo:
        for o in pool.imap_unordered(task, S, chunksize=4): fo.write(json.dumps(o) + '\n')
