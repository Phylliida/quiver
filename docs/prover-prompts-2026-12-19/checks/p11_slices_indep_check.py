# Coordinator check (2026-12-21) of p11_slices.simultaneous, independent of the prover's test file.
# (1) m-Kronecker, m = 3, 4: every exceptional is preprojective or preinjective, listed by the recurrence.
#     Rows F = -chi(-, p), G = -chi(q, -) for exceptionals p, q (Euler functionals); compare the verdict with the
#     existence of a listed exceptional with F < 0 and G < 0 (levels <= 60).
# (2) Random wild quivers on 3-4 vertices, random small rows: every True verdict returns a dimension vector with
#     q = 1, generic End = 1 and both signs negative (soundness of positive answers for any rows).
import sys
import random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_slices import simultaneous
from p11_mixed_indep_check import dim_end


def kronecker_exceptionals(m, levels):
    seq = [0, 1]
    while len(seq) < 2 * levels + 4:
        seq.append(m * seq[-1] - seq[-2])
    pre = [(seq[i], seq[i + 1]) for i in range(1, 2 * levels + 2)]      # (1,m), (m, m^2-1)... and (0,1)?
    pre = [(0, 1)] + [(seq[i], seq[i + 1]) for i in range(1, 2 * levels + 2)]
    return set(pre) | {(b, a) for a, b in pre}


def part1():
    total, nones = 0, 0
    for m in (3, 4):
        E = [[1, -m], [0, 1]]
        chi = lambda x, y: x[0] * y[0] + x[1] * y[1] - m * x[0] * y[1]
        exc = sorted(kronecker_exceptionals(m, 30), key=lambda v: v[0] + v[1])
        small = [v for v in exc if v[0] + v[1] <= 60]
        for p in small:
            for q in small:
                F = tuple(-chi((1 if i == 0 else 0, 1 if i == 1 else 0), p) for i in range(2))
                G = tuple(-chi(q, (1 if i == 0 else 0, 1 if i == 1 else 0)) for i in range(2))
                expected = any(F[0] * v[0] + F[1] * v[1] < 0 and G[0] * v[0] + G[1] * v[1] < 0 for v in exc)
                hit = simultaneous(E, F, G)
                # None = no transjective solution, regular ones not excluded; here every exceptional is transjective
                assert bool(hit['verdict']) == expected, (m, p, q, hit, expected)
                nones += hit['verdict'] is None
                if hit['verdict']:
                    v = hit['vector']
                    assert tuple(v) in exc and hit['values'][0] < 0 and hit['values'][1] < 0
                total += 1
    print('Kronecker m = 3, 4 against the full exceptional list:', total, 'row pairs OK (verdict None, i.e. no',
          'transjective solution and regular not excluded, in', nones, 'of them; all correct since no solution exists)')


def part2(trials=150, seed=21):
    rng = random.Random(seed)
    true_count = 0
    for _ in range(trials):
        n = rng.choice([3, 4])
        arrows, E = [], [[int(i == j) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                w = rng.choice([0, 1, 2, 3])
                arrows += [(i, j)] * w
                E[i][j] -= w
        F = tuple(rng.randint(-3, 3) for _ in range(n))
        G = tuple(rng.randint(-3, 3) for _ in range(n))
        try:
            hit = simultaneous(E, F, G)
        except ValueError:
            continue
        if hit.get('verdict'):
            v = hit['vector']
            if sum(v) > 40:
                continue
            q = sum(x * x for x in v) - sum(v[s] * v[h] for s, h in arrows)
            assert q == 1 and dim_end(v, arrows, rng) == 1, (arrows, F, G, hit)
            assert sum(F[i] * v[i] for i in range(n)) < 0 and sum(G[i] * v[i] for i in range(n)) < 0
            true_count += 1
    print('random wild/tame quivers: positive verdicts with exceptional witnesses:', true_count, 'OK')


if __name__ == '__main__':
    part1()
    part2()
