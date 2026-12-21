# Coordinator check (2026-12-21) of the prover's long-path family outside (C):
# vertices L, s, t_1..t_k, r; arrows L->s (3), s->t_1 (2), s->r (3), t_i->t_{i+1}, t_k->r; F = 2L - 4s - t_1, G = r - t_k.
# Claims: (1) (C) fails; (2) the interval module on [t_1, t_k] is a solution; (3) every exceptional solution contains
# all of t_1..t_k in its support (so witnesses can need support k). Bounded brute force for k = 4, 5.
# Also: on Q - L (deleting the source with F > 0) condition (C) holds and decide() answers YES.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_condition_c import decide


def family(k):
    n = k + 3            # 0 = L, 1 = s, 2..k+1 = t_1..t_k, k+2 = r
    r = k + 2
    A = [(0, 1)] * 3 + [(1, 2)] * 2 + [(1, r)] * 3 + [(i, i + 1) for i in range(2, k + 1)] + [(k + 1, r)]
    F = [0] * n; F[0] = 2; F[1] = -4; F[2] = -1
    G = [0] * n; G[r] = 1; G[k + 1] = -1
    return n, A, F, G


def main(seed=167):
    rng = random.Random(seed)
    for k, B in ((4, 3), (5, 2)):
        n, A, F, G = family(k)
        m = [[0] * n for _ in range(n)]
        for s, h in A:
            m[s][h] += 1
        viol = [(i, j) for i in range(n) for j in range(n) if i != j and
                m[i][j] < max(F[i], 0) * max(-F[j], 0) + max(-G[i], 0) * max(G[j], 0)]
        q = lambda x: sum(c * c for c in x) - sum(x[s] * x[h] for s, h in A)
        interval = [0, 0] + [1] * k + [0]
        print('k = %d: (C) violated at %s; interval %s: q %d End %d F %d G %d' % (
            k, viol, interval, q(interval), dim_end(interval, A, rng), sum(f * c for f, c in zip(F, interval)),
            sum(g * c for g, c in zip(G, interval))), flush=True)
        sols = []
        for x in product(range(B + 1), repeat=n):
            if sum(f * c for f, c in zip(F, x)) < 0 and sum(g * c for g, c in zip(G, x)) < 0 and q(x) == 1 \
                    and dim_end(x, A, rng) == 1:
                sols.append(x)
        partial = [x for x in sols if any(x[i] == 0 for i in range(2, k + 2))]
        print('  exceptional solutions with entries <= %d: %d; missing some t_i: %d %s' % (
            B, len(sols), len(partial), partial[:3]), flush=True)
        keep = [i for i in range(n) if i != 0]
        E = [[1 if i == j else -m[i][j] for j in keep] for i in keep]
        ev = []
        print('  on Q - L: decide = %s, trace %s' % (decide(E, [F[i] for i in keep], [G[i] for i in keep], trace=ev), ev),
              flush=True)


if __name__ == '__main__':
    main()
