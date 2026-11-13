"""E3: Lorentzian GCMs of rank 4..7: SLP from a timelike f' (g ~ Perron vector); crossings at spacelike lambda_T
('outside H^{r-1}').  For each game: number of outside crossings, rank and inertia of the span of the roots crossed
outside, whether they are consecutive (one block at the end), the set I of node indices fired after the exit and
the number of greedy 'phases' (maximal runs whose fired index set is a proper subset of [r]).  Exact rationals.
Seed ranges: < 100000 entries {0..5}, X in {12,20,30}; 100000.. X in {80,150,250}; 200000.. entries {0,1,2,3,6,10},
rank <= 7, X in {40,100}; >= 300000 entries {0,1,2,10}, rank 4..5.
usage: e3_outside.py OUT SEED N"""
import sys, json, random
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from slpr import slp_naive, inertia, random_gcm
import math


def solve(A, b):
    n = len(A)
    M = [[Fr(A[i][j]) for j in range(n)] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c] / M[c][c]
                M[i] = [M[i][k] - f * M[c][k] for k in range(n + 1)]
    return [M[i][n] / M[i][i] for i in range(n)]


def perron(A, iters=3000):
    """Perron vector u and root mu of K = 2I - A (float power iteration on K + I, exploration only)."""
    r = len(A)
    u = [1.0] * r
    mu = 0.0
    for _ in range(iters):
        v = [u[i] + sum((2 * (i == j) - A[i][j]) * u[j] for j in range(r)) for i in range(r)]
        s = max(v)
        mu = s - 1
        u = [x / s for x in v]
    return u, mu


def rank_and_inertia(vecs, A):
    if not vecs:
        return 0, (0, 0, 0)
    # basis via exact elimination on fractions
    rows = []
    for v in vecs:
        w = [Fr(x) for x in v]
        for (piv, b) in rows:
            if w[piv] != 0:
                f = w[piv] / b[piv]
                w = [w[k] - f * b[k] for k in range(len(w))]
        nz = next((k for k in range(len(w)) if w[k] != 0), None)
        if nz is not None:
            rows.append((nz, w))
    basis = [b for _, b in rows]
    G = [[sum(basis[a][i] * A[i][j] * basis[b][j] for i in range(len(A)) for j in range(len(A)))
          for b in range(len(basis))] for a in range(len(basis))]
    # inertia of rational Gram: scale to integers
    den = 1
    for row in G:
        for x in row:
            den = den * x.denominator // math.gcd(den, x.denominator)
    Gi = [[int(x * den) for x in row] for row in G]
    return len(basis), inertia(Gi)


def task(seed):
    rng = random.Random(seed)
    while True:
        if seed >= 300000:
            r = rng.choice([4, 5])
            A = random_gcm(r, [0, 0, 2, 2, 10, 10, 1], rng)
        else:
            r = rng.choice([4, 5, 6]) if seed < 200000 else rng.choice([4, 5, 6, 7])
            A = random_gcm(r, [0, 1, 2, 3, 3, 4, 5] if seed < 200000 else [0, 0, 1, 2, 3, 6, 10], rng)
        if inertia(A) == (r - 1, 1, 0):
            break
    # Perron vector of 2I - A -> g = (mu - 2) u, scaled to integers
    u, mu = perron(A)
    g = [max(1, int(round(1000 * x * (mu - 2) / max(u)))) for x in u]
    fp = solve(A, [-x for x in g])               # f' in simple-root coordinates
    ff = sum(fp[i] * A[i][j] * fp[j] for i in range(r) for j in range(r))
    if ff >= 0:
        return dict(seed=seed, skip='f not timelike')
    M = rng.choice([5, 50, 500])
    p = [rng.randint(-M, M) for _ in range(r)]
    h = [rng.randint(1, 20) for _ in range(r)]
    X = rng.choice([12, 20, 30]) if seed < 100000 else rng.choice([80, 150, 250]) if seed < 200000 else rng.choice([40, 100])
    H = min(h) * 2 ** X
    res = slp_naive(A, p, h, H, g=g, cap=20000, roots=True)
    z = solve(A, p)
    zz = sum(z[i] * A[i][j] * z[j] for i in range(r) for j in range(r))
    fz = sum(fp[i] * A[i][j] * z[j] for i in range(r) for j in range(r))
    # crossing times: T_t = g(beta_t)/v_t
    outs = []
    for t, (b, v) in enumerate(zip(res['betas'], res['vals'])):
        T = Fr(sum(g[i] * b[i] for i in range(r)), v)
        norm = ff + 2 * T * fz + T * T * zz
        outs.append(norm > 0)
    idx = [t for t, o in enumerate(outs) if o]
    consecutive = (not idx) or (idx == list(range(idx[0], len(outs))))
    rk, inert = rank_and_inertia([res['betas'][t] for t in idx], A)
    I = sorted(set(res['seq'][t] for t in idx))
    # greedy partition of the outside crossings into phases whose fired node sets are proper subsets of [r]
    phases = 0
    cur = set()
    for t in idx:
        if not cur or len(cur | {res['seq'][t]}) == r:
            phases += 1
            cur = {res['seq'][t]}
        else:
            cur.add(res['seq'][t])
    inert_I = inertia([[A[a][b] for b in I] for a in I]) if I else (0, 0, 0)
    return dict(seed=seed, r=r, A=A, p=p, X=X, kind=res['kind'], n=len(outs), nout=len(idx),
                consecutive=consecutive, rank_out=rk, inert_out=inert, I=I, inert_I=inert_I, phases=phases,
                ztype='space' if zz > 0 else ('time' if zz < 0 else 'null'), maxent=max(-A[i][j] for i in range(r) for j in range(r)))


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    from multiprocessing import Pool
    with Pool(40) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(task, range(s0, s0 + n), chunksize=4):
            fo.write(json.dumps(rec) + '\n')
