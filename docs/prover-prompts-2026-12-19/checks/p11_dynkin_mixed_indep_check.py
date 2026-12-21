# Coordinator check (2026-12-21): end-to-end test of p11_dynkin.optimum_mixed against brute force.
# Random Dynkin blocks (A_3, A_4 paths, D_4 star; random orientations) with r_in arrows mark -> i and r_out arrows
# i -> mark, cyclic attachments allowed. Brute force: exceptional (x, 1) on block + mark (q = 1 and generic End = 1
# over GF(p); valid for any quiver since the path algebra is hereditary). The minimum of g.x must equal the
# optimizer's value, and its vector must be one of the brute-force vectors.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_dynkin import optimum_mixed


def main(trials=60, seed=47):
    rng = random.Random(seed)
    shapes = [(3, [(0, 1), (1, 2)]), (4, [(0, 1), (1, 2), (2, 3)]), (4, [(0, 1), (0, 2), (0, 3)])]
    done, cyclic_cases = 0, 0
    for _ in range(trials):
        nB, edges = rng.choice(shapes)
        barrows = [(s, h) if rng.random() < 0.5 else (h, s) for s, h in edges]
        rin = [rng.randint(0, 1) for _ in range(nB)]
        rout = [rng.randint(0, 2) for _ in range(nB)]
        if not any(rin) or not any(rout):
            continue
        g = [rng.randint(-3, 3) for _ in range(nB)]
        E = [[int(i == j) for j in range(nB)] for i in range(nB)]
        for s, h in barrows:
            E[s][h] -= 1
        val, vec = optimum_mixed(E, rin, rout, g)
        full = list(barrows) + [(nB, b) for b in range(nB) for _ in range(rin[b])] + \
               [(b, nB) for b in range(nB) for _ in range(rout[b])]
        bound = max(5, max(vec) + 1)
        if (bound + 1) ** nB > 30000:
            continue
        qf = lambda x: sum(v * v for v in x) - sum(x[s] * x[h] for s, h in full)
        X = [x[:-1] for x in product(*([range(bound + 1)] * nB + [[1]])) if qf(x) == 1 and dim_end(x, full, rng) == 1]
        best = min(sum(a * b for a, b in zip(g, x)) for x in X)
        assert best == val and tuple(vec) in set(X), (barrows, rin, rout, g, val, vec, best)
        # crude cyclicity flag: some in-neighbour reaches some out-neighbour inside the block
        reach = {i: {i} for i in range(nB)}
        for _ in range(nB):
            for s, h in barrows:
                for i in range(nB):
                    if s in reach[i]:
                        reach[i].add(h)
        cyclic_cases += any(rout[j] for i in range(nB) if rin[i] for j in reach[i])
        done += 1
    print('optimum_mixed agrees with brute force on', done, 'random mixed blocks (', cyclic_cases,
          'with an oriented cycle through the mark ) OK')


if __name__ == '__main__':
    main()
