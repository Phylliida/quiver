#!/usr/bin/env python3
"""Numerical sanity checks for PHASE2-BLUEPRINT.md (guidance only; numerics never justify a statement).

Definitions mirror the Lean ones exactly:
  pos, mutate (Basic.lean), Seed.mutate / seedOf (Seeds.lean), sgnCol, gmat (GMat.lean),
  rowE (NZ.lean), leftE e k B = 1 + rowE (-e) k B (LeftEnd.lean), dkPhi (ClusterCat.lean).

Checks, at roots R = mutateSeq ks (+-B0) for random upper-labelled acyclic B0 of rank 3 (and 4):
  N0  sign-coherence of every column of (seedOf R q).C                       [RootSC R, the Phase II target]
  N1  row i of (seedOf R (q++[l])).C = dkPhi (-(seedOf R q).B) l (row i of (seedOf R q).C)
      (unconditional algebraic identity; the "Option Z" observation, BLUEPRINT-P2 section 6)
  N2  (seedOf R q).C = (gmat (-(mutateSeq q R)) q.reverse)^T                [Nakanishi II (3.5)]
  N3  gmat (mutate k R) (k::q) = (leftE eps k R)^T * gmat R q, eps = sign of row k of gmat R q,
      and row k of gmat R q is sign-coherent                                 [Nakanishi II (3.10), (b)(iv)]
  N4  principal extension P = [[R, -I], [I, 0]] (2n x 2n, det 1): for q with entries < n,
      (seedOf P q).C = [[C(R,q), *], [0, *]] and (seedOf P q).B top-left = mutateSeq q R
      (so RootSC P along mutable paths gives RootSC R; BLUEPRINT-P2 milestone P5)
  N5  gMut (mutate k R) k (gMut R k g) = g for random integer g (phiR_involutive, milestone P2)
Run:  python3 -I check_phase2.py [seed] [cases]
"""
import random, sys

def pos(x): return x if x > 0 else 0
def I(n): return [[1 if i == j else 0 for j in range(n)] for i in range(n)]
def T(A): return [list(r) for r in zip(*A)]
def mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]
def add(A, B): return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]
def neg(A): return [[-a for a in r] for r in A]

def mutate(k, B):
    n = len(B)
    return [[(-B[i][j] if (i == k or j == k) else
              B[i][j] + pos(B[i][k]) * pos(B[k][j]) - pos(-B[i][k]) * pos(-B[k][j]))
             for j in range(n)] for i in range(n)]
def mutateSeq(ks, B):
    for k in ks: B = mutate(k, B)
    return B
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
def leftE(e, k, B): return add(I(len(B)), rowE(-e, k, B))
def dkPhi(b, k, g):
    return [(-g[k] if j == k else (g[j] + pos(b[j][k]) * g[k] if g[k] >= 0 else g[j] + pos(b[k][j]) * g[k]))
            for j in range(len(g))]

def prin_ext(R):
    n = len(R)
    return [[(R[i][j] if i < n and j < n else (-1 if (i < n and j == i + n) else (1 if (i >= n and j == i - n) else 0)))
             for j in range(2 * n)] for i in range(2 * n)]

def gMut(b, l, g):
    return [(-g[l] if j == l else g[j] + pos(b[j][l]) * g[l] - b[j][l] * min(g[l], 0)) for j in range(len(g))]

def is_acyclic(B):
    n = len(B)
    indeg = [sum(1 for i in range(n) if B[i][j] > 0) for j in range(n)]
    out = {i: [j for j in range(n) if B[i][j] > 0] for i in range(n)}
    stack = [i for i in range(n) if indeg[i] == 0]; seen = 0
    while stack:
        i = stack.pop(); seen += 1
        for j in out[i]:
            indeg[j] -= 1
            if indeg[j] == 0: stack.append(j)
    return seen == n
def col_sc(C):
    n = len(C)
    return all(all(C[i][a] >= 0 for i in range(n)) or all(C[i][a] <= 0 for i in range(n)) for a in range(n))

def random_upper(n, rng, wmax):
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            w = rng.randint(0, wmax); B[i][j] = w; B[j][i] = -w
    return B

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    cases = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rng = random.Random(seed)
    fails = {"N0": 0, "N1": 0, "N2": 0, "N3": 0, "N4": 0, "N5": 0}
    checks = {"N0": 0, "N1": 0, "N2": 0, "N3": 0, "N4": 0, "N5": 0}
    nonacyc = 0
    for _ in range(cases):
        n = 3 if rng.random() < 0.75 else 4
        B0 = random_upper(n, rng, 3)
        sign = rng.choice([1, -1])
        ks = [rng.randrange(n) for _ in range(rng.randint(0, 5))]
        R = mutateSeq(ks, B0 if sign == 1 else neg(B0))
        if not is_acyclic(R): nonacyc += 1
        q = [rng.randrange(n) for _ in range(rng.randint(0, 7))]
        Bq, Cq = seedOf(R, q)
        checks["N0"] += 1; fails["N0"] += (not col_sc(Cq))
        for l in range(n):
            _, C2 = seedOf(R, q + [l])
            checks["N1"] += 1
            if any(C2[i] != dkPhi(neg(Bq), l, Cq[i]) for i in range(n)): fails["N1"] += 1
        checks["N2"] += 1
        if Cq != T(gmat(neg(Bq), q[::-1])): fails["N2"] += 1
        G = gmat(R, q)
        for k in range(n):
            row = G[k]
            rsc = all(x >= 0 for x in row) or all(x <= 0 for x in row)
            eps = 1 if all(x >= 0 for x in row) else -1
            lhs = gmat(mutate(k, R), [k] + q)
            rhs = mul(T(leftE(eps, k, R)), G)
            checks["N3"] += 1
            if not (rsc and lhs == rhs): fails["N3"] += 1
        P = prin_ext(R)
        BP, CP = seedOf(P, q)
        ok = all(CP[i][j] == Cq[i][j] for i in range(n) for j in range(n)) and \
             all(CP[i][j] == 0 for i in range(n, 2 * n) for j in range(n)) and \
             all(BP[i][j] == Bq[i][j] for i in range(n) for j in range(n))
        checks["N4"] += 1; fails["N4"] += (not ok)
        for k in range(n):
            g = [rng.randint(-5, 5) for _ in range(n)]
            checks["N5"] += 1; fails["N5"] += (gMut(mutate(k, R), k, gMut(R, k, g)) != g)
    print(f"seed={seed} cases={cases} non-acyclic roots={nonacyc}")
    for key in checks: print(f"  {key}: {checks[key]} checks, {fails[key]} failures")

if __name__ == "__main__":
    main()
