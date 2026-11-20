"""Classify orders by (sign of dominant eigenvalue, signature of A, definiteness of A on x'^perp)
and measure root-window growth (roots with 0 < psi <= 2 max psi(e_i)) by BFS depth."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf, eigsy, matrix as mpmat, polyroots
mp.dps = 50

def info(U, s=mpf('1.12')):
    n = len(U); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    ev = list(eigsy(mpmat(A), eigvals_only=True))
    sig = (sum(e > 1e-20 for e in ev), sum(e < -1e-20 for e in ev), sum(abs(e) <= 1e-20 for e in ev))
    bv, err = S.beacon(U, s)
    if err: return sig, None, None, err
    c = [[-x for x in row] for row in S.mat_mul(S.inv_unitri(U), S.T(U))]
    roots = sorted(polyroots(S.charpoly(c), maxsteps=500, extraprec=300), key=abs)
    eps = 1 if roots[-1].real > 0 else -1
    return sig, eps, bv, None

def window(U, bv, depth):
    n = len(U); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    ht = lambda v: sum(v[k] * bv[k] for k in range(n))
    H = 2 * max(abs(bv[k]) for k in range(n))
    seen = {tuple(int(k == i) for k in range(n)) for i in range(n)}; frontier = set(seen); out = []
    for d in range(depth):
        nxt = set()
        for v in frontier:
            for i in range(n):
                a = sum(v[p] * A[p][i] for p in range(n))
                w = tuple(v[k] - (a if k == i else 0) for k in range(n))
                if w not in seen and tuple(-x for x in w) not in seen:
                    seen.add(w); nxt.add(w)
        frontier = nxt
        out.append(sum(1 for v in seen if 0 < abs(ht(v)) <= H))
    return out

if __name__ == '__main__':
    rank = int(sys.argv[1]); depth = int(sys.argv[2]); rng = random.Random(5)
    cats = {}
    if rank == 3:
        inst = []
        for a in range(2, 8):
            for b in range(2, 8):
                for c in range(2, 8):
                    B = [[0, a, -c], [-a, 0, b], [c, -b, 0]]
                    for o in itertools.permutations(range(3)): inst.append(((a, b, c, o), S.companion(B, o)))
    else:
        inst = []
        for _ in range(int(sys.argv[3])):
            B = [[0] * rank for _ in range(rank)]
            for i in range(rank):
                for j in range(i + 1, rank):
                    x = rng.randint(-5, 5); B[i][j] = x; B[j][i] = -x
            inst.append((tuple(map(tuple, B)), S.companion(B, list(range(rank)))))
    for tag, U in inst:
        sig, eps, bv, err = info(U)
        if err: continue
        n = len(U)
        good = (eps == 1 and sig == (n - 1, 1, 0)) or (eps == -1 and sig == (1, n - 1, 0))
        key = (eps, sig, good)
        cats.setdefault(key, []).append((tag, U, bv))
    for key, L in sorted(cats.items(), key=lambda kv: str(kv[0])):
        print(key, len(L), flush=True)
        if not key[2]:
            for tag, U, bv in L[:3]:
                print('   ', tag, window(U, bv, depth), flush=True)
