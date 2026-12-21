# Coordinator check (2026-12-20): independent separator {v, w} with large boundary dimensions.
# v -> a -> w and v -> d -> w, m arrows on each edge. Exceptional vectors with v, w > 0 must have max(v, w) >= m;
# (m, 1, m, 0) in order (v, a, w, d) is exceptional.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main():
    rng = random.Random(6)
    for m in (2, 3, 4):
        arrows = [(0, 1)] * m + [(1, 2)] * m + [(0, 3)] * m + [(3, 2)] * m
        q = lambda k: sum(x * x for x in k) - sum(k[s] * k[h] for s, h in arrows)
        k0 = (m, 1, m, 0)
        assert q(k0) == 1 and dim_end(k0, arrows, rng) == 1
        bad = []
        for k in product(range(2 * m + 2), repeat=4):
            if k[0] > 0 and k[2] > 0 and max(k[0], k[2]) < m and q(k) == 1 and dim_end(k, arrows, rng) == 1:
                bad.append(k)
        print('m', m, '(m,1,m,0) exceptional; exceptionals with 0 < v, w < m (entries <=', 2 * m + 1, '):', bad)
        assert not bad
    print('OK')


if __name__ == '__main__':
    main()
