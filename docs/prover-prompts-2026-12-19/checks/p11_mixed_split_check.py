# Coordinator check (2026-12-21) of the prover's mixed-attachment splitting: for a Dynkin block B with r_in arrows
# u -> b and r_out arrows b -> u (u one-dimensional), every exceptional (x, 1) on B u {u} has x = l + r with
#   l = P1 (P1^T E^T P1)^{-1} P1^T r_in   (incoming one-way formula),  r = P2 (P2^T E P2)^{-1} P2^T r_out,
# P1, P2 simples of wide subcategories, chi(r, l) = 0 and chi(l, r) = r_in . r + r_out . l
# (Hom(R, L) = Ext(R, L) = 0, Hom(L, R) = Hom(P, R) + Hom(L, I), Ext(L, R) = 0). Necessity test by brute force.
import sys
import random
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_wide_formula_check import generic, dim_hom, solve


def acyclic(n, arrows):
    succ = {i: [] for i in range(n)}
    for s, h in arrows:
        succ[s].append(h)
    state = [0] * n
    def dfs(v):
        state[v] = 1
        for w in succ[v]:
            if state[w] == 1 or (state[w] == 0 and not dfs(w)):
                return False
        state[v] = 2
        return True
    return all(state[v] or dfs(v) for v in range(n))


def semibricks(nB, barrows, rng):
    qB = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in barrows)
    roots = [x for x in product(range(3), repeat=nB) if any(x) and qB(x) == 1 and dim_end(x, barrows, rng) == 1]
    reps = {x: generic(x, barrows, rng) for x in roots}
    orth = {(a, b): dim_hom(a, reps[a], b, reps[b], barrows) == 0 for a in roots for b in roots if a != b}
    out = [()]
    for k in range(1, nB + 1):
        for S in combinations(roots, k):
            if all(orth[(a, b)] and orth[(b, a)] for a, b in combinations(S, 2)):
                out.append(S)
    return out


def formula(S, M, rvec, nB):
    if not S:
        return tuple([0] * nB)
    k = len(S)
    G = [[sum(S[i][a] * M[a][b] * S[j][b] for a in range(nB) for b in range(nB)) for j in range(k)] for i in range(k)]
    y = solve(G, [sum(S[i][a] * rvec[a] for a in range(nB)) for i in range(k)])
    x = tuple(sum(y[i] * S[i][a] for i in range(k)) for a in range(nB))
    return tuple(int(v) for v in x) if all(v.denominator == 1 for v in x) else None


def main(trials=300, seed=41):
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
        ET = [list(r) for r in zip(*E)]
        chi = lambda a, b: sum(a[i] * E[i][j] * b[j] for i in range(nB) for j in range(nB))
        sb = semibricks(nB, barrows, rng)
        Ls = {formula(S, ET, rin, nB) for S in sb} - {None}
        Rs = {formula(S, E, rout, nB) for S in sb} - {None}
        qf = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in full)
        exc = [x[:-1] for x in product(*([range(7)] * nB + [[1]])) if qf(x) == 1 and dim_end(x, full, rng) == 1]
        for x in exc:
            ok = any(all(l[i] + r[i] == x[i] for i in range(nB)) and chi(r, l) == 0 and
                     chi(l, r) == sum(rin[i] * r[i] + rout[i] * l[i] for i in range(nB))
                     for l in Ls for r in Rs)
            assert ok, (barrows, rin, rout, x)
        done += 1
        print('block', barrows, 'r_in', rin, 'r_out', rout, ':', len(exc), 'exceptionals, all split as L + R')
    print('mixed splitting: necessity verified on', done, 'blocks OK')


if __name__ == '__main__':
    main()
