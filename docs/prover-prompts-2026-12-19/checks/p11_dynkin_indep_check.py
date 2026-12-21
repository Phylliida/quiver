# Coordinator check (2026-12-21): end-to-end test of p11_dynkin.optimum against brute force.
# Random Dynkin blocks (paths A_3, A_4 and the D_4 star, random orientations), random exit counts r and objectives g:
# min g.x over exceptional (x, 1) on B u {sink} (brute force, generic End over GF(p)) must equal optimum(E, r, g),
# and the returned x must be one of the brute-force vectors.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_dynkin import optimum


def brute(nB, barrows, r, bound, rng):
    full = list(barrows) + [(b, nB) for b in range(nB) for _ in range(r[b])]
    qf = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in full)
    return [x[:-1] for x in product(*([range(bound + 1)] * nB + [[1]]))
            if qf(x) == 1 and dim_end(x, full, rng) == 1]


def main(trials=24, seed=37):
    rng = random.Random(seed)
    shapes = [(3, [(0, 1), (1, 2)]), (4, [(0, 1), (1, 2), (2, 3)]), (4, [(0, 1), (0, 2), (0, 3)])]
    done = 0
    for _ in range(trials):
        nB, edges = rng.choice(shapes)
        barrows = [(s, h) if rng.random() < 0.5 else (h, s) for s, h in edges]
        r = [rng.randint(0, 2) for _ in range(nB)]
        if not any(r):
            r[rng.randrange(nB)] = 1
        g = [rng.randint(-3, 3) for _ in range(nB)]
        E = [[int(i == j) for j in range(nB)] for i in range(nB)]
        for s, h in barrows:
            E[s][h] -= 1
        val, vec = optimum(E, r, g)
        bound = max(6, max(vec) + 1)
        if bound ** nB > 20000:
            bound = int(20000 ** (1 / nB))
            if max(vec) > bound:
                continue
        X = brute(nB, barrows, r, bound, rng)
        best = min(sum(gi * xi for gi, xi in zip(g, x)) for x in X)
        assert best == val and tuple(vec) in set(X), (barrows, r, g, val, vec, best)
        done += 1
    print('optimum() agrees with brute force on', done, 'random blocks OK')


if __name__ == '__main__':
    main()
