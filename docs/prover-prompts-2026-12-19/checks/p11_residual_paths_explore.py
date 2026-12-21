# Coordinator exploration (2026-12-21) of the residual path shapes after contraction: T a path t = a_0 - a_1 - ... - a_L
# (any orientations) with u -> t (single arrow, the unit mark) and only the far end a_L adjacent to v (a_L =p=> v);
# W a singleton w with u =q=> w and w -> v. Reflected rows F' = k_u - k_t, G' = k_v - k_w.
# For each shape: does an exceptional with F' < 0 and G' < 0 exist with entries <= B?  (q = 1 filter, then End = 1.)
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def main(seed=61):
    rng = random.Random(seed)
    rows = []
    for L in (1, 2):
        for orient in product((0, 1), repeat=L):          # 0: a_j -> a_{j+1}, 1: a_{j+1} -> a_j
            for p in (1, 2):
                for q in (1, 2):
                    n = L + 4                              # u=0, a_0..a_L = 1..L+1, w = L+2, v = L+3
                    u, w, v = 0, L + 2, L + 3
                    A = [(u, 1)] + [(L + 1, v)] * p + [(u, w)] * q + [(w, v)]
                    for j, o in enumerate(orient):
                        A.append((1 + j, 2 + j) if o == 0 else (2 + j, 1 + j))
                    B = 6 if n <= 5 else 4
                    best = None
                    for k in product(range(B + 1), repeat=n):
                        if k[u] < k[1] and k[v] < k[w] and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
                            if best is None or sum(k) < sum(best):
                                best = k
                    rows.append((L, orient, p, q, B, best))
                    print('L=%d orient=%s p=%d q=%d (entries<=%d): %s' % (L, orient, p, q, B,
                          'solution ' + str(best) if best else 'none'), flush=True)


if __name__ == '__main__':
    main()
