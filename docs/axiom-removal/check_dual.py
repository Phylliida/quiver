#!/usr/bin/env python3
"""Numerical sanity checks for docs/axiom-removal/BLUEPRINT.md (support only; never a proof).

Definitions mirror the Lean ones:
  pos, mutate (Basic.lean); Seed.mutate / seedOf (Seeds.lean); sgnCol, rowE, gmat (GMat.lean, NZ.lean);
  companion U (Roots.lean: U_ab = 1 if a=b, -B_ab if a<b, 0 else); cartan A (2 on diag, -|b_ij| off);
  reflMat S v = 1 - v (v^T S); coxeter Phi = reflProd cartan simple = s_0 s_1 ... s_{n-1};
  projClass i = U^{-T} e_i (Spectral.lean); dualBasis D = U^{-T} gmat (GMat.lean), dvec = columns of D;
  srcRound = [0, 1, ..., n-1] (NegPattern.lean).

Checks at the acyclic root B0 (random upper-labelled, rank 3..5, weights 0..3), random paths ks:
  S0  D^T U C = I  (dualBasis_spec, sanity of the mirror)
  S1  (*)  every d_a is <= 0, or d_a = projClass i for some i          [Lemma D, sign form]
  S2  (alpha) c_a <= 0  ==>  d_a <= 0
  S3  (beta)  c_a >= 0  ==>  e_a := -Phi d_a >= 0, where E = -Phi D is the LEFT chi0-dual (C^T U E = I)
  S4  (gamma) for positive real roots beta among the e_a: Phi^{-1} beta < 0  iff  beta = injClass i = U^{-1} e_i
  S5  (**) if d_a = projClass k and k is a source of B0 (column k of U = e_k), then c_a = e_k
  S5' compatibility: if d_a = projClass k then d_b(k) = 0 for every b with d_b <= 0
  S6  an ST order exists: positives first, chi0-Gram unitriangular, same-sign pairs a<b have Gram_ab <= 0
  S7  (TS) d(rev(srcRound) ++ ks) = Theta(d(ks)), Theta v = Phi^{-1} v unless v = projClass i, Theta(projClass i) = -projClass i
  S7' (TS+) d(srcRound ++ ks) = Theta^{-1}(d(ks)), Theta^{-1} v = Phi v unless v = -projClass i, then projClass i
  S8  row k of gmat B0 ks is sign-coherent for every source k of B0
  S9  left-end signs along the source round: for the seed s = t0.(srcRound ++ ks) and the root r_j = t0.srcPrefix j
      (exchange matrix R_j, vertex j a source), row j of gmat R_j ([j..n-1] ++ ks) is sign-coherent, and it is
      nonnegative iff -projClass_{B0} j is a column of d(ks)   (the class-level description used to port PrefixRoot)
Run:  python3 -I check_dual.py [seed] [cases] [maxlen] [ranks, e.g. 3,4,5]   (paths without immediate repetitions)
"""
import random, sys, itertools
from fractions import Fraction

def pos(x): return x if x > 0 else 0
def I(n): return [[1 if i == j else 0 for j in range(n)] for i in range(n)]
def T(A): return [list(r) for r in zip(*A)]
def mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]
def mulv(A, v): return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]
def add(A, B): return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]
def neg(A): return [[-a for a in r] for r in A]
def col(A, j): return [A[i][j] for i in range(len(A))]

def inv(A):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    out = [[M[i][n + j] for j in range(n)] for i in range(n)]
    assert all(x.denominator == 1 for r in out for x in r)
    return [[int(x) for x in r] for r in out]

def mutate(k, B):
    n = len(B)
    return [[(-B[i][j] if (i == k or j == k) else
              B[i][j] + pos(B[i][k]) * pos(B[k][j]) - pos(-B[i][k]) * pos(-B[k][j]))
             for j in range(n)] for i in range(n)]
def seed_mutate(k, B, C):
    n = len(B)
    C2 = [[(-C[i][j] if j == k else
            C[i][j] + pos(C[i][k]) * pos(B[k][j]) - pos(-C[i][k]) * pos(-B[k][j]))
           for j in range(n)] for i in range(n)]
    return mutate(k, B), C2
def seedOf(B0, ks):
    B, C = B0, I(len(B0))
    for k in ks: B, C = seed_mutate(k, B, C)
    return B, C
def sgnCol(C, k): return 1 if all(C[i][k] >= 0 for i in range(len(C))) else -1
def rowE(s, k, B):
    n = len(B)
    return [[((-2 if j == k else pos(s * B[k][j])) if a == k else 0) for j in range(n)] for a in range(n)]
def gmat(B0, ks):
    n = len(B0); B, C, G = B0, I(n), I(n)
    for k in ks:
        G = mul(G, T(add(I(n), rowE(sgnCol(C, k), k, B))))
        B, C = seed_mutate(k, B, C)
    return G

def companion(B):
    n = len(B)
    return [[1 if a == b else (-B[a][b] if a < b else 0) for b in range(n)] for a in range(n)]
def cartan(B):
    n = len(B)
    return [[2 if i == j else -abs(B[i][j]) for j in range(n)] for i in range(n)]
def reflMat(S, v):
    n = len(v); vS = [sum(v[i] * S[i][j] for i in range(n)) for j in range(n)]
    return [[int(i == j) - v[i] * vS[j] for j in range(n)] for i in range(n)]
def coxeter(B):
    n = len(B); A = cartan(B); P = I(n)
    for a in range(n):
        P = mul(P, reflMat(A, [int(i == a) for i in range(n)]))
    return P

def nonneg(v): return all(x >= 0 for x in v)
def nonpos(v): return all(x <= 0 for x in v)

def random_upper(n, rng, wmax):
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            w = rng.randint(0, wmax); B[i][j] = w; B[j][i] = -w
    return B

def dual(B0, ks):
    U = companion(B0)
    return mul(inv(T(U)), gmat(B0, ks))

def st_order_exists(C, U):
    n = len(C)
    cs = [col(C, a) for a in range(n)]
    for perm in itertools.permutations(range(n)):
        sg = [1 if nonneg(cs[a]) else -1 for a in perm]
        if any(sg[i] == -1 and sg[j] == 1 for i in range(n) for j in range(i + 1, n)): continue
        G = [[sum(cs[a][i] * U[i][j] * cs[b][j] for i in range(n) for j in range(n)) for b in perm] for a in perm]
        if any(G[i][i] != 1 for i in range(n)): continue
        if any(G[i][j] != 0 for i in range(n) for j in range(i)): continue
        if any(G[i][j] > 0 for i in range(n) for j in range(i + 1, n) if sg[i] == sg[j]): continue
        return True
    return False

MAXLEN = 8
RANKS = [3, 3, 4, 4, 5]

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    cases = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    global MAXLEN
    MAXLEN = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    global RANKS
    if len(sys.argv) > 4: RANKS = [int(x) for x in sys.argv[4].split(',')]
    rng = random.Random(seed)
    names = ["S0", "S1", "S2", "S3", "S4", "S5", "S5'", "S6", "S7", "S7'", "S8", "S9"]
    fails = {k: 0 for k in names}; checks = {k: 0 for k in names}
    projhits = 0; srchits = 0
    for case in range(cases):
        n = rng.choice(RANKS)
        B0 = random_upper(n, rng, 3)
        U = companion(B0); Ui = inv(U); UiT = T(Ui); Phi = coxeter(B0); Phii = inv(Phi)
        proj = [col(UiT, i) for i in range(n)]
        injc = [col(Ui, i) for i in range(n)]
        sources = [k for k in range(n) if all(B0[i][k] <= 0 for i in range(n))]
        L = rng.randint(0, MAXLEN); ks = []
        while len(ks) < L:
            k = rng.randrange(n)
            if not ks or ks[-1] != k: ks.append(k)
        B, C = seedOf(B0, ks)
        D = dual(B0, ks)
        G = gmat(B0, ks)
        checks["S0"] += 1; fails["S0"] += (mul(mul(T(D), U), C) != I(n))
        E = neg(mul(Phi, D))
        assert mul(mul(T(C), U), E) == I(n), "left dual identity E = -Phi D failed"
        for a in range(n):
            c = col(C, a); d = col(D, a); e = col(E, a)
            checks["S1"] += 1
            isproj = [i for i in range(n) if d == proj[i]]
            if not (nonpos(d) or isproj): fails["S1"] += 1
            if isproj: projhits += 1
            if nonpos(c):
                checks["S2"] += 1; fails["S2"] += (not nonpos(d))
            if nonneg(c):
                checks["S3"] += 1; fails["S3"] += (not nonneg(e))
                if nonneg(e):
                    checks["S4"] += 1
                    neg_after = nonpos(mulv(Phii, e))
                    isinj = e in injc
                    fails["S4"] += (neg_after != isinj)
            for k in isproj:
                if k in sources:
                    srchits += 1
                    checks["S5"] += 1; fails["S5"] += (c != [int(i == k) for i in range(n)])
                for b in range(n):
                    if b != a and nonpos(col(D, b)):
                        checks["S5'"] += 1; fails["S5'"] += (col(D, b)[k] != 0)
        if n <= 5:
            checks["S6"] += 1; fails["S6"] += (not st_order_exists(C, U))
        rnd = list(range(n))
        D2 = dual(B0, rnd[::-1] + ks)
        D3 = dual(B0, rnd + ks)
        for a in range(n):
            d = col(D, a)
            th = [-x for x in d] if d in proj else mulv(Phii, d)
            checks["S7"] += 1; fails["S7"] += (col(D2, a) != th)
            negd = [-x for x in d]
            thi = negd if negd in proj else mulv(Phi, d)
            checks["S7'"] += 1; fails["S7'"] += (col(D3, a) != thi)
        for k in sources:
            row = G[k]
            checks["S8"] += 1; fails["S8"] += (not (nonneg(row) or nonpos(row)))
        dcols = [col(D, a) for a in range(n)]
        for j in range(n):
            Rj = B0
            for k in range(j): Rj = mutate(k, Rj)
            Gj = gmat(Rj, list(range(j, n)) + ks)
            row = Gj[j]
            sc = nonneg(row) or nonpos(row)
            pos_row = sc and nonneg(row) and any(x > 0 for x in row)
            target = [-x for x in proj[j]] in dcols
            checks["S9"] += 1; fails["S9"] += (not sc) or (pos_row != target)
    print("seed", seed, "cases", cases, "projective-type duals", projhits, "source hits", srchits)
    for k in names:
        print(f"  {k}: {checks[k]} checks, {fails[k]} failures")

if __name__ == "__main__":
    main()
