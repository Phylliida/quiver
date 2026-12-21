# Coordinator check (2026-12-20): surjectivity varies inside a boundary cone. H on (v, a, w, d, t):
# v=>a, a->w, v=>d, d->w, d->t, w->t, 3 x (v->t); F = 2v - a, G = t - d; S = {v, w}.
# K_n = (1, n, n, n, 0): q = n^2 - 4n + 1 (1 at n = 4, -2 at n = 3). Side dimension vectors (1, n, n) on A u S and
# (1, n, n, 0) on S u D are rigid (generic End = q) for n = 3, 4.
import sys
import random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main():
    rng = random.Random(8)
    H = [(0, 1), (0, 1), (1, 2), (0, 3), (0, 3), (3, 2), (3, 4), (2, 4), (0, 4), (0, 4), (0, 4)]
    q = lambda k, arr: sum(x * x for x in k) - sum(k[s] * k[h] for s, h in arr)
    left = [(0, 1), (0, 1), (1, 2)]                              # v, a, w
    right = [(0, 1), (0, 1), (1, 2), (1, 3), (2, 3), (0, 3), (0, 3), (0, 3)]   # v, d, w, t
    for n in (3, 4):
        K = (1, n, n, n, 0)
        print('n', n, 'K', K, 'q', q(K, H), 'F', 2 * K[0] - K[1], 'G', K[4] - K[3],
              'generic End', dim_end(K, H, rng))
        L, R = (1, n, n), (1, n, n, 0)
        for name, k, arr in (('A u S', L, left), ('S u D', R, right)):
            e = dim_end(k, arr, rng)
            print('   side', name, k, 'q', q(k, arr), 'generic End', e, 'rigid' if e == q(k, arr) else 'NOT rigid')
            assert e == q(k, arr)
    assert q((1, 4, 4, 4, 0), H) == 1 and dim_end((1, 4, 4, 4, 0), H, rng) == 1
    assert q((1, 3, 3, 3, 0), H) == -2
    print('OK')


if __name__ == '__main__':
    main()
