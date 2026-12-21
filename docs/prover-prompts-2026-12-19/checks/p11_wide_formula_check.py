# Coordinator check (2026-12-21) of the prover's Dynkin-block formula: for a block B with Euler matrix E and exit
# vector r (r_b arrows b -> u, u a sink), the x with (x, 1) exceptional on B u {u} are exactly
# x = P (P^T E P)^{-1} P^T r, P = dimension vectors of the simples of a wide subcategory of mod B (semibricks).
# Hom between indecomposables is computed from generic representations over GF(p).
import sys
import random
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end, rank_mod, P as PR


def generic(x, arrows, rng):
    return {(k, t, h): [[rng.randrange(PR) for _ in range(x[t])] for _ in range(x[h])]
            for k, (t, h) in enumerate(arrows)}


def dim_hom(x, X, y, Y, arrows):
    n = len(x)
    off, s = [0] * n, 0
    for v in range(n):
        off[v] = s; s += y[v] * x[v]          # phi_v : X_v -> Y_v, y_v x x_v
    rows = []
    for k, (t, h) in enumerate(arrows):
        A, B = X[(k, t, h)], Y[(k, t, h)]     # A: x_h x x_t, B: y_h x y_t ; phi_h A = B phi_t
        for i in range(y[h]):
            for j in range(x[t]):
                row = [0] * s
                for l in range(x[h]):
                    row[off[h] + i * x[h] + l] += A[l][j]
                for l in range(y[t]):
                    row[off[t] + l * x[t] + j] -= B[i][l]
                rows.append([v % PR for v in row])
    return s - (rank_mod(rows, s) if rows and s else 0)


def solve(M, b):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [v - f * w for v, w in zip(A[r], A[c])]
    return [A[i][n] for i in range(n)]


def check(nB, barrows, r, rng):
    E = [[int(i == j) for j in range(nB)] for i in range(nB)]
    for s, h in barrows:
        E[s][h] -= 1
    qB = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in barrows)
    roots = [x for x in product(range(3), repeat=nB) if any(x) and qB(x) == 1 and dim_end(x, barrows, rng) == 1]
    reps = {x: generic(x, barrows, rng) for x in roots}
    orth = {(a, b): dim_hom(a, reps[a], b, reps[b], barrows) == 0 for a in roots for b in roots if a != b}
    semis = [()]
    for k in range(1, nB + 1):
        for S in combinations(roots, k):
            if all(orth[(a, b)] and orth[(b, a)] for a, b in combinations(S, 2)):
                semis.append(S)
    formula = set()
    for S in semis:
        if not S:
            formula.add(tuple([0] * nB)); continue
        k = len(S)
        G = [[sum(S[i][a] * E[a][b] * S[j][b] for a in range(nB) for b in range(nB)) for j in range(k)] for i in range(k)]
        rhs = [sum(S[i][a] * r[a] for a in range(nB)) for i in range(k)]
        y = solve(G, rhs)
        x = tuple(sum(y[i] * S[i][a] for i in range(k)) for a in range(nB))
        assert all(v.denominator == 1 and v >= 0 for v in x), (S, x)
        formula.add(tuple(int(v) for v in x))
    # brute force on B u {u}, u = last vertex
    full = list(barrows) + [(b, nB) for b in range(nB) for _ in range(r[b])]
    bound = max(max(x) for x in formula) + 1
    qf = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in full)
    brute = {x[:-1] for x in product(*([range(bound + 1)] * nB + [[1]]))
             if qf(x) == 1 and dim_end(x, full, rng) == 1}
    return len(semis), formula == brute, len(formula)


def main():
    rng = random.Random(31)
    cases = [(3, [(0, 1), (1, 2)]), (3, [(0, 1), (2, 1)]), (3, [(1, 0), (1, 2)]),
             (4, [(0, 1), (1, 2), (2, 3)]), (4, [(0, 1), (2, 1), (3, 1)])]
    for nB, barrows in cases:
        for _ in range(3):
            r = [rng.randint(0, 2) for _ in range(nB)]
            if not any(r):
                r[0] = 1
            ns, ok, nf = check(nB, barrows, r, rng)
            print('block', barrows, 'r', r, ': semibricks', ns, ' distinct x', nf, ' formula == brute force:', ok)
            assert ok
    print('OK')


if __name__ == '__main__':
    main()
