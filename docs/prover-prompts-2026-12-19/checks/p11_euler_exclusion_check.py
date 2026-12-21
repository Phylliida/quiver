# Coordinator check (2026-12-21) of the prover's Euler exclusion in the normalized disjoint-support setting:
# F = sum_{i in PF} F_i k_i - k_u, G = sum_{j in PG} G_j k_j - k_v, every arrow into u is one of the F_i arrows i -> u,
# every arrow out of v is one of the G_j arrows v -> j, u and v nonadjacent and without neutral neighbours; other
# arrows arbitrary (acyclic). Claim: no exceptional K with F(K) < 0 and G(K) < 0.
# Random instances, bounded brute force (entries <= B); any hit refutes the claim.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def instance(rng):
    nf, ng = rng.choice([(1, 1), (1, 2), (2, 1)])
    nn = rng.choice([0, 0, 1])
    u, v = 0, 1
    PF = list(range(2, 2 + nf))
    PG = list(range(2 + nf, 2 + nf + ng))
    NN = list(range(2 + nf + ng, 2 + nf + ng + nn))
    n = 2 + nf + ng + nn
    while True:
        order = list(range(n))
        rng.shuffle(order)
        pos = {a: k for k, a in enumerate(order)}
        if all(pos[i] < pos[u] for i in PF) and all(pos[v] < pos[j] for j in PG):
            break
    Fc = {i: rng.choice([1, 1, 2]) for i in PF}
    Gc = {j: rng.choice([1, 1, 2]) for j in PG}
    A = [(i, u) for i in PF for _ in range(Fc[i])] + [(v, j) for j in PG for _ in range(Gc[j])]
    for a in range(n):
        for b in range(n):
            if a == b or pos[a] > pos[b]:
                continue
            if b == u or a == v:                       # no extra arrows into u or out of v
                continue
            if {a, b} == {u, v}:
                continue
            if (a in NN and b in (u, v)) or (b in NN and a in (u, v)):
                continue
            if rng.random() < 0.35:
                A += [(a, b)] * rng.choice([1, 1, 2])
    F = [0] * n
    G = [0] * n
    F[u] = -1
    G[v] = -1
    for i in PF:
        F[i] = Fc[i]
    for j in PG:
        G[j] = Gc[j]
    return n, A, F, G


def main(trials=150, seed=97):
    rng = random.Random(seed)
    for t in range(trials):
        n, A, F, G = instance(rng)
        B = 4 if n <= 5 else 3
        for k in product(range(B + 1), repeat=n):
            if sum(f * c for f, c in zip(F, k)) < 0 and sum(g * c for g, c in zip(G, k)) < 0 \
                    and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
                print('REFUTATION', n, sorted(A), F, G, k)
                raise SystemExit(1)
    print('%d random instances satisfying the hypotheses (n = 4..7, entries <= 4 for n <= 5, <= 3 otherwise): '
          'no solution; OK' % trials)


if __name__ == '__main__':
    main()
