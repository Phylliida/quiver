"""E7b: (UG) with affine completions. Forward play of the numbers game where, besides single firings and periodic
jumps, a macro-firing may complete the sub-game of a connected affine sub-diagram J in closed form (translation
by the nearest lattice vector d A_J mu, then single firings inside J). Same instances as E7 (same seeds).
usage: e7b_ug.py OUT SEED0 NTASKS"""
import sys, json, random, math, itertools
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import e7_ug

def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            for k in range(c, n): M[i][k] -= f * M[c][k]
    return d

def connected(A, J):
    J = list(J); seen = {J[0]}; st = [J[0]]
    while st:
        x = st.pop()
        for y in J:
            if y not in seen and A[x][y] != 0: seen.add(y); st.append(y)
    return len(seen) == len(J)

def affine_subsets(A):
    r = len(A); out = []
    for k in range(2, r + 1):
        for J in itertools.combinations(range(r), k):
            if not connected(A, J): continue
            AJ = [[A[a][b] for b in J] for a in J]
            if det(AJ) != 0: continue
            if all(det([[A[a][b] for b in K] for a in K]) > 0 for kk in range(1, k) for K in itertools.combinations(J, kk)):
                # null vector
                import sympy
                ns = sympy.Matrix(AJ).nullspace()
                if len(ns) != 1: continue
                v = ns[0]; den = sympy.ilcm(*[x.q for x in v]); v = [int(x * den) for x in v]
                g = math.gcd(*v); v = [x // g for x in v]
                if v[0] < 0: v = [-x for x in v]
                if min(v) <= 0: continue
                j0 = next(i for i, x in enumerate(v) if x == 1)
                out.append((J, v, j0))
    return out

def solve(Mx, b):
    n = len(Mx); M = [[Fraction(Mx[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0); M[c], M[p] = M[p], M[c]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c] / M[c][c]; M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]

def complete(p, A, J, m, j0):
    """end of the J-subgame from p (J connected affine with null vector m, affine node index j0; requires
    d = sum m_j p_j < 0): translate by t_mu (Kac 6.5.2) with mu rounding the finite part, then single firings in J.
    -> (p', number of single firings after the translation)."""
    r = len(A); d = sum(m[a] * p[J[a]] for a in range(len(J)))
    J0 = [J[a] for a in range(len(J)) if a != j0]
    A0 = [[A[x][y] for y in J0] for x in J0]
    mu = [round(x) for x in solve(A0, [Fraction(-p[x], d) for x in J0])]
    ymu = sum(mu[a] * p[J0[a]] for a in range(len(J0)))                 # (y, mu~)
    mumu = sum(mu[a] * A0[a][b] * mu[b] for a in range(len(J0)) for b in range(len(J0)))
    q = []
    for k in range(r):
        kd = sum(m[a] * A[k][J[a]] for a in range(len(J)))               # (alpha_k, delta)
        kmu = sum(mu[a] * A[k][J0[a]] for a in range(len(J0)))           # (alpha_k, mu~)
        num = 2 * p[k] - 2 * kd * ymu + (2 * kmu - mumu * kd) * d
        assert num % 2 == 0
        q.append(num // 2)
    singles = 0
    while True:
        pos = [x for x in J if q[x] > 0]
        if not pos: break
        x = max(pos, key=lambda z: q[z]); q = e7_ug.fire(q, x, A); singles += 1
        assert singles < 10 ** 6
    return q, singles

def forward_aff(p, A, affs, P_max):
    r = len(A); macro = 0; comps = 0; singles = 0
    while True:
        pos = [i for i in range(r) if p[i] > 0]
        if not pos: break
        best = None
        for (J, m, j0) in affs:
            d = sum(m[a] * p[J[a]] for a in range(len(J)))
            if d >= 0 or not any(p[x] > 0 for x in J): continue
            size = max(abs(p[x]) for x in J)
            if size >= 4 * len(J) * (-d) and (best is None or size > best[0]): best = (size, J, m, j0)
        if best is not None:
            p, sg = complete(p, A, best[1], best[2], best[3]); macro += 1 + sg; comps += 1; singles += sg
            continue
        i = max(pos, key=lambda k: p[k]); p = e7_ug.fire(p, i, A); macro += 1; singles += 1
    return p, macro, comps

def task(seed):
    rec = e7_ug.task(seed)          # regenerate the instance: rerun the build-up deterministically
    rng = random.Random(seed)
    r = rng.choice([2, 3, 3, 4, 4, 5, 5, 6, 7])
    wts = rng.choice([[0, 1, 2], [0, 1, 1, 2], [0, 1, 2, 3], [1, 2], [0, 2], [1, 2, 3]])
    A = [[2] * r for _ in range(r)]
    for a in range(r):
        for b in range(a + 1, r): w = rng.choice(wts); A[a][b] = A[b][a] = -w
    for a in range(r): A[a][a] = 2
    p = [-rng.randint(0, 3) for _ in range(r)]
    if not any(p): p[0] = -1
    L = rng.choice([50, 200, 1000, 4000]); strategy = rng.choice(['slow', 'random'])
    for _ in range(L):
        neg = [i for i in range(r) if p[i] < 0]
        if not neg: break
        if strategy == 'slow': i = min(neg, key=lambda k: sum(abs(x) for x in e7_ug.fire(p, k, A)))
        else: i = rng.choice(neg)
        p = e7_ug.fire(p, i, A)
        if max(abs(x) for x in p) > 1 << 4000: break
    affs = affine_subsets(A)
    # reference end (uncompressed play)
    q = list(p)
    while True:
        pos = [i for i in range(r) if q[i] > 0]
        if not pos: break
        q = e7_ug.fire(q, max(pos, key=lambda k: q[k]), A)
    pe, macro, comps = forward_aff(list(p), A, affs, 2 * r + 2)
    rec.update(macro_aff=macro, comps=comps, same_end=(pe == q), naff=len(affs))
    return rec

if __name__ == '__main__':
    out, seed0, nt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    with Pool(56) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(task, [seed0 * 1000000 + t for t in range(nt)], chunksize=4):
            f.write(json.dumps(rec) + '\n'); f.flush()
