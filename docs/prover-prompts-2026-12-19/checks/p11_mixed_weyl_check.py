# Coordinator check (2026-12-21) of the prover's mixed formula: for a Dynkin block with r_in arrows u -> b and r_out
# arrows b -> u (u one-dimensional), the x with (x, 1) exceptional are exactly
#   x = (1 - a^{-1}) lam + (1 - b) mu,  lam = C^{-1} r_in, mu = C^{-1} r_out, C = E + E^T,
# over length-additive factorizations w = a b in [1, c] (absolute length) with r_in^T (1 - w) mu = 0.
# The Coxeter element c (and its convention) is calibrated by requiring {(1 - w) mu : w in [1, c]} to equal the
# one-way set X_out from (W); then the mixed set is compared with brute force on random A_3 blocks.
import sys
import random
from fractions import Fraction
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_mixed_split_check import acyclic, semibricks, formula


def mat_mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))) for i in range(len(A)))


def mat_vec(A, v):
    return tuple(sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A)))


def rank(M):
    A = [[Fraction(x) for x in row] for row in M]
    r = 0
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def inverse(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return tuple(tuple(A[i][n + j] for j in range(n)) for i in range(n))


def weyl(C):
    n = len(C)
    I = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    gens = [tuple(tuple(int(i == j) - (C[k][j] if i == k else 0) for j in range(n)) for i in range(n))
            for k in range(n)]
    seen, frontier = {I}, [I]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                h = mat_mul(g, s)
                if h not in seen:
                    seen.add(h); nxt.append(h)
        frontier = nxt
    return gens, seen, I


def topo(n, arrows):
    indeg = [0] * n
    for s, h in arrows:
        indeg[h] += 1
    order, ready = [], [v for v in range(n) if indeg[v] == 0]
    while ready:
        v = ready.pop(0); order.append(v)
        for s, h in arrows:
            if s == v:
                indeg[h] -= 1
                if indeg[h] == 0:
                    ready.append(h)
    return order


def main(trials=300, seed=43):
    rng = random.Random(seed)
    done = 0
    for _ in range(trials):
        nB = 3
        barrows = [(0, 1) if rng.random() < 0.5 else (1, 0), (1, 2) if rng.random() < 0.5 else (2, 1)]
        rin = [rng.randint(0, 1) for _ in range(nB)]
        rout = [rng.randint(0, 2) for _ in range(nB)]
        if not any(rin) or not any(rout):
            continue
        full = list(barrows) + [(nB, b) for b in range(nB) for _ in range(rin[b])] + \
               [(b, nB) for b in range(nB) for _ in range(rout[b])]
        if not acyclic(nB + 1, full):
            continue
        E = [[int(i == j) for j in range(nB)] for i in range(nB)]
        for s, h in barrows:
            E[s][h] -= 1
        C = [[E[i][j] + E[j][i] for j in range(nB)] for i in range(nB)]
        gens, W, I = weyl(C)
        ell = {w: rank([[w[i][j] - I[i][j] for j in range(nB)] for i in range(nB)]) for w in W}
        Ci = inverse(C)
        lam, mu = mat_vec(Ci, rin), mat_vec(Ci, rout)
        sb = semibricks(nB, barrows, rng)
        Xout = {formula(S, E, rout, nB) for S in sb}
        one_minus = lambda w, v: tuple(v[i] - mat_vec(w, v)[i] for i in range(nB))
        o = topo(nB, barrows)
        c1 = I
        for k in o:
            c1 = mat_mul(c1, gens[k])
        cands = []
        for c in (c1, inverse(c1)):
            c = tuple(tuple(int(x) for x in row) for row in c)
            interval = {w for w in W if ell[w] + ell[mat_mul(inverse(w), c)] == ell[c]}
            interval = {tuple(tuple(int(x) for x in row) for row in w) for w in interval}
            if {one_minus(w, mu) for w in interval} == {tuple(Fraction(v) for v in x) for x in Xout}:
                cands.append(interval)
        assert cands, 'no Coxeter convention reproduces (W)'
        interval = cands[0]
        mixed = set()
        for a in W:
            ainv = tuple(tuple(int(x) for x in row) for row in inverse(a))
            for b in W:
                w = mat_mul(a, b)
                if w not in interval or ell[a] + ell[b] != ell[w]:
                    continue
                if sum(rin[i] * one_minus(w, mu)[i] for i in range(nB)) != 0:
                    continue
                x = tuple(p + q for p, q in zip(one_minus(ainv, lam), one_minus(b, mu)))
                if all(v.denominator == 1 and v >= 0 for v in x):
                    mixed.add(tuple(int(v) for v in x))
        qf = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in full)
        bound = max(7, max(max(x) for x in mixed) + 1)
        brute = {x[:-1] for x in product(*([range(bound + 1)] * nB + [[1]])) if qf(x) == 1 and dim_end(x, full, rng) == 1}
        print('block', barrows, 'r_in', rin, 'r_out', rout, ': brute', len(brute), 'formula', len(mixed),
              ' equal:', brute == mixed)
        assert brute == mixed, (sorted(brute - mixed), sorted(mixed - brute))
        done += 1
    print('mixed Weyl formula equals brute force on', done, 'blocks OK')


if __name__ == '__main__':
    main()
