# Coordinator check (2026-12-20): two-mark example. v -> z <- w with m arrows each into z,
# f = 2m(m^2-1)(v+w) - (2m^2-1) z. Lists all f-negative exceptional vectors (entries bounded) and their marks (v, w).
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main():
    rng = random.Random(4)
    for m in (2, 3):
        arrows = [(0, 2)] * m + [(1, 2)] * m
        f = lambda k: 2 * m * (m * m - 1) * (k[0] + k[1]) - (2 * m * m - 1) * k[2]
        q = lambda k: k[0] ** 2 + k[1] ** 2 + k[2] ** 2 - m * k[2] * (k[0] + k[1])
        B = 2 * m * m + 3
        found = [k for k in product(range(B + 1), repeat=3)
                 if any(k) and q(k) == 1 and f(k) < 0 and dim_end(k, arrows, rng) == 1]
        print('m', m, 'f-negative exceptionals (entries <=', B, '):', found)
        both = [k for k in found if k[0] > 0 and k[1] > 0]
        assert both == [(m, m, 2 * m * m - 1)]
        assert (1, 0, m) in found and (0, 1, m) in found
    print('OK: meeting both v and w forces marks (m, m); witnesses meeting one vertex have mark 1')


if __name__ == '__main__':
    main()
