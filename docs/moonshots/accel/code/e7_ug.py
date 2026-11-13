"""E7: the (UG) question directly on numbers games (exact integers). Random symmetric GCMs A of rank r (weights in
{0,1,2,3}); an adversarial build-up (reverse game from a dominant p_end <= 0, always firing the negative coordinate
that increases ||p||_1 least), then the forward play from p with compression of periodic stretches whose orbit is
quadratic (p N^3 = 0). Records build-up length l, macro-firings, log2 max|p|. usage: e7_ug.py OUT SEED0 NTASKS"""
import sys, json, random, math
from multiprocessing import Pool

def fire(p, i, A):
    pi = p[i]; return [p[k] - pi * A[i][k] for k in range(len(p))]

def matmul(X, Y):
    return [[sum(X[a][k] * Y[k][b] for k in range(len(Y))) for b in range(len(Y[0]))] for a in range(len(X))]

def fire_matrix(i, A):
    r = len(A); F = [[int(a == b) for b in range(r)] for a in range(r)]   # p -> p F (row vector)
    for k in range(r): F[i][k] -= A[i][k]
    return F

def forward(p, A, P_max):
    r = len(A); firings = 0; jumps = 0; hist = []; total = 0
    while True:
        pos = [i for i in range(r) if p[i] > 0]
        if not pos: break
        i = max(pos, key=lambda k: p[k])          # any choice gives the same length (strong convergence)
        p = fire(p, i, A); firings += 1; total += 1; hist.append(i)
        for per in range(1, P_max + 1):
            if len(hist) >= 2 * per and hist[-per:] == hist[-2 * per:-per]:
                pat = hist[-per:]
                g = [[int(a == b) for b in range(r)] for a in range(r)]
                for k in pat: g = matmul(g, fire_matrix(k, A))
                N = [[g[a][b] - (a == b) for b in range(r)] for a in range(r)]
                N2 = matmul(N, N); N3 = matmul(N2, N)
                if any(sum(p[a] * N3[a][b] for a in range(r)) for b in range(r)): break
                def at(R):
                    return [p[b] + sum(p[a] * (R * N[a][b] + R * (R - 1) // 2 * N2[a][b]) for a in range(r)) for b in range(r)]
                def ok(q):
                    for k in pat:
                        if q[k] <= 0: return False
                        q = fire(q, k, A)
                    return True
                if not ok(at(0)) or not ok(at(1)): break
                lo, hi = 1, 2
                while ok(at(hi)): lo, hi = hi, 2 * hi
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if ok(at(mid)): lo = mid
                    else: hi = mid
                p = at(lo + 1); jumps += 1; total += (lo + 1) * per; hist = []
                break
    return firings, jumps, total

def task(seed):
    rng = random.Random(seed)
    r = rng.choice([2, 3, 3, 4, 4, 5, 5, 6, 7])
    wts = rng.choice([[0, 1, 2], [0, 1, 1, 2], [0, 1, 2, 3], [1, 2], [0, 2], [1, 2, 3]])
    A = [[2] * r for _ in range(r)]
    for a in range(r):
        for b in range(a + 1, r): w = rng.choice(wts); A[a][b] = A[b][a] = -w
    for a in range(r): A[a][a] = 2
    p = [-rng.randint(0, 3) for _ in range(r)]
    if not any(p): p[0] = -1
    L = rng.choice([50, 200, 1000, 4000]); l = 0
    strategy = rng.choice(['slow', 'random'])
    for _ in range(L):
        neg = [i for i in range(r) if p[i] < 0]
        if not neg: break
        if strategy == 'slow':
            i = min(neg, key=lambda k: sum(abs(x) for x in fire(p, k, A)))
        else: i = rng.choice(neg)
        p = fire(p, i, A); l += 1
        if max(abs(x) for x in p) > 1 << 4000: break
    lg = math.log2(1 + max(abs(x) for x in p))
    f, j, tot = forward(p, A, 2 * r + 2)
    return dict(seed=seed, r=r, A=[A[a][b] for a in range(r) for b in range(a + 1, r)], strategy=strategy,
                l=l, total=tot, firings=f, jumps=j, log2p=round(lg, 1))

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(56) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=4):
            f.write(json.dumps(rec) + '\n'); f.flush()
