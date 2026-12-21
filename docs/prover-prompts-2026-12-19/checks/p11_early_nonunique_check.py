# Coordinator check (2026-12-21): non-unique neutral types on a crossed side. Vertices a, v, w, e, t_1..t_k;
# arrows a->v, a->t_j, t_j => w (2 each), v->e, w->e; F = a - v, G = e - w. Minimum total 8 with a = 0, v = e = 1,
# w = 4, t_j = 2 for one j (claimed by the prover).
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main():
    rng = random.Random(13)
    for k in (1, 2):
        a, v, w, e = 0, 1, 2, 3
        t = list(range(4, 4 + k))
        n = 4 + k
        arrows = [(a, v), (v, e), (w, e)] + [(a, tj) for tj in t] + [(tj, w) for tj in t for _ in range(2)]
        q = lambda x: sum(y * y for y in x) - sum(x[s] * x[h] for s, h in arrows)
        best, mins = None, []
        for x in product(range(5), repeat=n):
            tot = sum(x)
            if tot == 0 or tot > 8 or x[a] - x[v] >= 0 or x[e] - x[w] >= 0 or q(x) != 1:
                continue
            if dim_end(x, arrows, rng) != 1:
                continue
            if best is None or tot < best:
                best, mins = tot, [x]
            elif tot == best:
                mins.append(x)
        print('k', k, 'order (a,v,w,e,t..) minimum total', best, 'minimisers', mins)
        assert best == 8 and len(mins) == k
    print('OK')


if __name__ == '__main__':
    main()
