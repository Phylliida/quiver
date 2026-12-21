# Coordinator check (2026-12-21) of the bypass test (P11-REGULAR "Bypassing a vertex with both kinds of incidence"):
# normalized disjoint rows F = sum_A F_i k_i - k_u (prescribed i =F_i=> u), G = sum_D G_j k_j - k_v (prescribed
# v =G_j=> j), u, v nonadjacent; I = in-neighbours of u outside A nonempty, u has an out-arrow; neutral vertices allowed.
# Claim: a solution exists iff the bypass (delete u, shortcut every two-path through u) has a G-negative exceptional
# meeting I.  Bounded comparison on random instances:
#   - every bypass witness found (entries <= B) lifts (k_u = incoming sum) to a solution of the original (exact check);
#   - whenever the original has a solution (entries <= B) the bypass must have a witness; if none is found within the
#     bound the instance is reported as unresolved (box), never as a confirmation.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def instance(rng):
    while True:
        u, v = 0, 1
        nf, ng, nn = rng.choice([(1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 1, 0), (2, 1, 1), (1, 2, 1)])
        PF = list(range(2, 2 + nf))
        PG = list(range(2 + nf, 2 + nf + ng))
        n = 2 + nf + ng + nn
        order = list(range(n))
        rng.shuffle(order)
        pos = {a: k for k, a in enumerate(order)}
        if not (all(pos[i] < pos[u] for i in PF) and all(pos[v] < pos[j] for j in PG)):
            continue
        A = [(i, u) for i in PF] + [(v, j) for j in PG]          # unit coefficients F_i = G_j = 1
        for a in range(n):
            for b in range(n):
                if a == b or pos[a] > pos[b] or {a, b} == {u, v}:
                    continue
                if (b == u and a in PF) or (a == v and b in PG):
                    continue
                if rng.random() < 0.35:
                    A.append((a, b))
        I = sorted({s for s, h in A if h == u and s not in PF})
        if I and any(s == u for s, h in A):
            F = [0] * n
            G = [0] * n
            F[u] = G[v] = -1
            for i in PF:
                F[i] = 1
            for j in PG:
                G[j] = 1
            return n, A, F, G, I


def main(trials=80, seed=107, B=3):
    rng = random.Random(seed)
    u = 0
    stats = {'yes_both': 0, 'no_both': 0, 'unresolved': 0}
    for t in range(trials):
        n, A, F, G, I = instance(rng)
        rest = [a for a in range(n) if a != u]
        idx = {a: k for k, a in enumerate(rest)}
        ins = [s for s, h in A if h == u]
        outs = [h for s, h in A if s == u]
        bA = [(idx[s], idx[h]) for s, h in A if u not in (s, h)] + [(idx[s], idx[h]) for s in ins for h in outs]
        Gb = [G[a] for a in rest]
        Ib = [idx[i] for i in I]
        wit = None
        for kb in product(range(B + 1), repeat=n - 1):
            if any(kb[i] > 0 for i in Ib) and sum(g * c for g, c in zip(Gb, kb)) < 0 \
                    and qf(kb, bA) == 1 and dim_end(kb, bA, rng) == 1:
                wit = kb
                break
        if wit is not None:
            k = [0] * n
            for a in rest:
                k[a] = wit[idx[a]]
            k[u] = sum(k[s] for s in ins)
            assert qf(k, A) == 1 and dim_end(k, A, rng) == 1 and sum(f * c for f, c in zip(F, k)) < 0 \
                and sum(g * c for g, c in zip(G, k)) < 0, ('lift fails', n, sorted(A), k)
            stats['yes_both'] += 1
            continue
        sol = None
        for k in product(range(B + 1), repeat=n):
            if sum(f * c for f, c in zip(F, k)) < 0 and sum(g * c for g, c in zip(G, k)) < 0 \
                    and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
                sol = k
                break
        if sol is None:
            stats['no_both'] += 1
        else:
            stats['unresolved'] += 1
            print('UNRESOLVED (original solution, no bypass witness within the box):', n, sorted(A), F, G, sol, flush=True)
    print('%d instances: bypass witness found and lifted %d; neither found %d; original solution without bypass witness '
          'in the box %d' % (trials, stats['yes_both'], stats['no_both'], stats['unresolved']))


if __name__ == '__main__':
    main()
