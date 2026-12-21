# Coordinator check (2026-12-21) of the prover's solution of the reflected residual with both marks directly attached.
# Reflected picture: u source, v sink, F' = k_u - k_t, G' = k_v - k_w; arrows u->t, t =p=> v, u =q=> w, w -> v,
# plus (when T has a second vertex i next to t) t->i or i->t and i =r=> v.
#   (1) the two explicit constructions: Euler norm 1, generic End = 1, F' < 0, G' < 0;
#   (2) both trees singletons: brute force finds no solution (entries <= B);
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end

U, T, I, W, V = 0, 1, 2, 3, 4


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def arrows_of(p, q, r, orient):
    A = [(U, T)] + [(T, V)] * p + [(U, W)] * q + [(W, V)]
    if orient is not None:
        A += [(T, I)] if orient == 'ti' else [(I, T)]
        A += [(I, V)] * r
    return A


def main(seed=59):
    rng = random.Random(seed)
    n1 = 0
    for p in (1, 2):
        for q in (1, 2):
            for r in (0, 1, 2):
                for orient in ('ti', 'it'):
                    A = arrows_of(p, q, r, orient)
                    if orient == 'ti':
                        x = p + q + r
                        k = [x, x + p, x, q * x, 1]
                    else:
                        x = p + q
                        k = [x, x + p + r, p + r, q * x, 1]
                    assert qf(k, A) == 1, (p, q, r, orient, k, qf(k, A))
                    assert dim_end(k, A, rng) == 1, (p, q, r, orient, k)
                    assert k[U] - k[T] < 0 and k[V] - k[W] < 0
                    n1 += 1
    print('(1) explicit constructions: %d cases (p,q in {1,2}, r in {0,1,2}, both orientations) exceptional with both signs' % n1)
    B = 6
    n2 = 0
    for p in (1, 2, 3):
        for q in (1, 2, 3):
            A = [(0, 1)] + [(1, 3)] * p + [(0, 2)] * q + [(2, 3)]     # u=0, t=1, w=2, v=3
            sols = [k for k in product(range(B + 1), repeat=4)
                    if k[0] < k[1] and k[3] < k[2] and qf(k, A) == 1 and dim_end(k, A, rng) == 1]
            assert not sols, (p, q, sols[:3])
            n2 += 1
    print('(2) both trees singletons: %d (p,q) pairs in {1,2,3}^2, no solution with entries <= %d' % (n2, B))
    # (3) dropped: a box brute force is redundant with the explicit witnesses of (1); a first version with a fixed box
    # (u<5, t<8, i<5, w<9, v<3) failed at p=q=2, r=1 because the witness [5,7,5,10,1] lies outside the box.
    print('OK')


if __name__ == '__main__':
    main()
