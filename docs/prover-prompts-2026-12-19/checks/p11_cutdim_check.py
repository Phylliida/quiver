# Coordinator check (2026-12-20): z->a->b->c->d with m arrows b->c, F = -k_z, G = -k_d. Checks that (1,1,1,m,m) is
# exceptional and that every two-sign exceptional of minimal total dimension has k_c = m (m = 2..5).
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main():
    rng = random.Random(11)
    for m in range(2, 6):
        arrows = [(0, 1), (1, 2)] + [(2, 3)] * m + [(3, 4)]
        q = lambda k: sum(x * x for x in k) - sum(k[t] * k[h] for t, h in arrows)
        best, mins = None, []
        for k in product(range(1, m + 3), repeat=5):
            tot = sum(k)
            if tot > 2 * m + 3 or q(k) != 1:
                continue
            if dim_end(k, arrows, rng) != 1:
                continue
            if best is None or tot < best:
                best, mins = tot, [k]
            elif tot == best:
                mins.append(k)
        print('m', m, 'minimum total', best, 'minimisers', mins)
        assert best == 2 * m + 3 and all(k[3] == m for k in mins)
    print('OK')


if __name__ == '__main__':
    main()
