# Coordinator check (2026-12-21): two unit branches a -> t_i -> w (i = 1, 2), a -> v -> e, q arrows w -> e.
# Claim (prover): every exceptional with a < v (F = a - v < 0) has w <= 2 q e, with equality attained.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main(B=5):
    rng = random.Random(23)
    for q in (1, 2):
        # order (a, v, e, w, t1, t2)
        arrows = [(0, 1), (1, 2), (0, 4), (0, 5), (4, 3), (5, 3)] + [(3, 2)] * q
        qf = lambda x: sum(y * y for y in x) - sum(x[s] * x[h] for s, h in arrows)
        worst, count, tight = None, 0, []
        for x in product(range(B + 1), repeat=6):
            a, v, e, w = x[:4]
            if not (a < v) or e == 0 or qf(x) != 1:
                continue
            if dim_end(x, arrows, rng) != 1:
                continue
            count += 1
            ratio = Fraction(w, 2 * q * e)
            if worst is None or ratio > worst:
                worst = ratio
            if w == 2 * q * e:
                tight.append(x)
        print('q', q, ': exceptionals with a < v, e > 0, entries <=', B, ':', count,
              ' max w/(2qe) =', worst, ' tight examples:', tight[:4])
        assert worst <= 1 and tight
    print('OK')


from fractions import Fraction

if __name__ == '__main__':
    main()
