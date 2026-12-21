# Coordinator check (2026-12-21): two distinct neutral fillers necessary. Order (a, v, e, w, t1, t2);
# arrows a->v, v->e, w->e, a->t1, t1->w, a->t2, t2->w (all single); F = a - v, G = e - w.
# Claim: (0,1,1,2,1,1) is a solution and every solution has t1, t2 > 0; with one branch deleted no solution.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def search(arrows, n, F, G, bound, rng):
    q = lambda x: sum(y * y for y in x) - sum(x[s] * x[h] for s, h in arrows)
    out = []
    for x in product(range(bound + 1), repeat=n):
        if any(x) and F(x) < 0 and G(x) < 0 and q(x) == 1 and dim_end(x, arrows, rng) == 1:
            out.append(x)
    return out


def main(bound=4):
    rng = random.Random(17)
    F = lambda x: x[0] - x[1]
    G = lambda x: x[2] - x[3]
    full = [(0, 1), (1, 2), (3, 2), (0, 4), (4, 3), (0, 5), (5, 3)]
    sols = search(full, 6, F, G, bound, rng)
    print('full quiver: two-sign exceptionals with entries <=', bound, ':', sorted(sols, key=sum))
    assert (0, 1, 1, 2, 1, 1) in sols and all(x[4] > 0 and x[5] > 0 for x in sols)
    one = [(0, 1), (1, 2), (3, 2), (0, 4), (4, 3)]
    sols1 = search(one, 5, F, G, bound + 2, rng)
    print('one branch deleted (affine 5-cycle): two-sign exceptionals with entries <=', bound + 2, ':', sols1)
    assert not sols1
    print('OK')


if __name__ == '__main__':
    main()
