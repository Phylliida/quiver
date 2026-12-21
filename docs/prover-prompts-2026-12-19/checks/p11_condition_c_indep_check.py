# Coordinator check (2026-12-21): end-to-end comparison of the prover's decision procedure under (C)
# (checks/p11_condition_c.py, decide(euler, F, G, trace=None) -> bool, euler E_ii = 1, E_ij = -m_ij) against
# exhaustive search.
# Instances: random acyclic quivers on n = 3..5 vertices (vertex order = topological order), random rows F, G with
# entries in [-2, 2] such that every F-positive precedes every F-negative and every G-negative precedes every
# G-positive; then arrows are raised to satisfy (C): m_ij >= [F_i]+[-F_j]+ + [-G_i]+[G_j]+.
# Reference: an exceptional K (q(K) = 1 and generic End = 1) with F(K) < 0 and G(K) < 0, entries <= B.
#   decide False but a witness found  -> REFUTATION (printed, counted);
#   decide True and no witness in box -> UNRESOLVED (box too small or false YES), retried with a larger box.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_condition_c import decide


def qf(k, A):
    return sum(c * c for c in k) - sum(k[s] * k[h] for s, h in A)


def instance(rng):
    while True:
        n = rng.choice([3, 4, 4, 5])
        F = [rng.choice([-2, -1, -1, 0, 0, 1, 1, 2]) for _ in range(n)]
        G = [rng.choice([-2, -1, -1, 0, 0, 1, 1, 2]) for _ in range(n)]
        if not any(f < 0 for f in F) or not any(g < 0 for g in G):
            continue
        if any(F[i] > 0 and F[j] < 0 and i > j for i in range(n) for j in range(n)):
            continue
        if any(G[i] < 0 and G[j] > 0 and i > j for i in range(n) for j in range(n)):
            continue
        m = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                need = max(F[i], 0) * max(-F[j], 0) + max(-G[i], 0) * max(G[j], 0)
                m[i][j] = need + (rng.random() < 0.3) * rng.choice([1, 1, 2])
        return n, m, F, G


def brute(n, m, F, G, B, rng):
    A = [(i, j) for i in range(n) for j in range(n) for _ in range(m[i][j])]
    for k in product(range(B + 1), repeat=n):
        if sum(f * c for f, c in zip(F, k)) < 0 and sum(g * c for g, c in zip(G, k)) < 0 \
                and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
            return k
    return None


def main(trials=300, seed=131):
    rng = random.Random(seed)
    stats = dict(yes=0, no=0, refuted=0, unresolved=0)
    cases = {}
    for t in range(trials):
        n, m, F, G = instance(rng)
        E = [[1 if i == j else -m[i][j] for j in range(n)] for i in range(n)]
        ev = []
        ans = decide(E, F, G, trace=ev)
        for e in ev:
            cases[e] = cases.get(e, 0) + 1
        B = 4 if n <= 4 else 3
        w = brute(n, m, F, G, B, rng)
        if ans and w is None:
            w = brute(n, m, F, G, B + 2, rng)
        if ans and w is not None:
            stats['yes'] += 1
        elif not ans and w is None:
            stats['no'] += 1
        elif not ans and w is not None:
            stats['refuted'] += 1
            print('REFUTATION: decide False but witness', w, 'm =', m, 'F =', F, 'G =', G, flush=True)
        else:
            stats['unresolved'] += 1
            print('UNRESOLVED: decide True, no witness up to', B + 2, 'm =', m, 'F =', F, 'G =', G, flush=True)
    print('%d instances: YES agreed %d, NO agreed (bounded) %d, refutations %d, unresolved YES %d' % (
        trials, stats['yes'], stats['no'], stats['refuted'], stats['unresolved']))
    print('dispatch cases visited:', dict(sorted(cases.items())))


if __name__ == '__main__':
    main()
