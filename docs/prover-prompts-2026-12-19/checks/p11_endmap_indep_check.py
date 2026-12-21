# Coordinator check (2026-12-20): the endpoint-injection example a->b, b=>c, a->d, F = k_a - k_b, G = -k_d.
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from itertools import product
import random


def main():
    rng = random.Random(4)
    arrows = [(0, 1), (1, 2), (1, 2), (0, 3)]  # a=0, b=1, c=2, d=3
    q = lambda x: sum(v * v for v in x) - sum(x[t] * x[h] for t, h in arrows)
    F = lambda x: x[0] - x[1]
    G = lambda x: -x[3]
    k = (1, 4, 2, 1)
    print('q', q(k), 'F', F(k), 'G', G(k), 'End', dim_end(k, arrows, rng))
    assert q(k) == 1 and F(k) < 0 and G(k) < 0 and dim_end(k, arrows, rng) == 1
    smaller = [x for x in product(range(9), repeat=4) if sum(x) < sum(k) and F(x) < 0 and G(x) < 0 and q(x) == 1]
    exc = [x for x in smaller if dim_end(x, arrows, rng) == 1]
    print('smaller two-sign q=1 vectors', len(smaller), 'exceptional among them', exc)
    assert not exc
    print('OK')


if __name__ == '__main__':
    main()
