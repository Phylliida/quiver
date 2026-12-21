# Coordinator check (2026-12-21) of the prover's contraction for mixed orientations (normalized setting):
# F = sum_A F_i k_i - k_u, G = sum_D G_j k_j - k_v, prescribed arrows i =F_i=> u (i in A), v =G_j=> j (j in D);
# extra arrows into u (from outside A) and out of v (to outside D); u, v nonadjacent; no neutral vertices.
# Contraction: make the combined incoming map at u and the combined outgoing map at v isomorphisms; the new quiver
# deletes u, v and adds an arrow s -> t for every two-path s -> u -> t and s -> v -> t. Rows become
# F' = -(extra-in sum at u), G' = -(extra-out sum at v).
# The check: on random instances satisfying the prover's hypothesis (both extra sums present, u has an out-arrow or v
# an in-arrow), (1) the new quiver has a component meeting both extra bundles, (2) a sincere exceptional on it
# (brute force) lifts (k_u = in-sum, k_v = out-sum) to an exceptional of the original quiver with F < 0 and G < 0.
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
        nf, ng = rng.choice([(1, 1), (1, 2), (2, 1), (2, 2)])
        u, v = 0, 1
        PF = list(range(2, 2 + nf))
        PG = list(range(2 + nf, 2 + nf + ng))
        n = 2 + nf + ng
        order = list(range(n))
        rng.shuffle(order)
        pos = {a: k for k, a in enumerate(order)}
        if not (all(pos[i] < pos[u] for i in PF) and all(pos[v] < pos[j] for j in PG)):
            continue
        Fc = {i: rng.choice([1, 1, 2]) for i in PF}
        Gc = {j: rng.choice([1, 1, 2]) for j in PG}
        A = [(i, u) for i in PF for _ in range(Fc[i])] + [(v, j) for j in PG for _ in range(Gc[j])]
        extra_in = extra_out = 0
        u_out = v_in = False
        for a in range(n):
            for b in range(n):
                if a == b or pos[a] > pos[b] or {a, b} == {u, v}:
                    continue
                if b == u and a in PF:
                    continue
                if a == v and b in PG:
                    continue
                if rng.random() < 0.4:
                    A.append((a, b))
                    extra_in += b == u
                    extra_out += a == v
                    u_out |= a == u
                    v_in |= b == v
        if extra_in and extra_out and (u_out or v_in):
            F = [0] * n
            G = [0] * n
            F[u] = G[v] = -1
            for i in PF:
                F[i] = Fc[i]
            for j in PG:
                G[j] = Gc[j]
            return n, A, F, G


def sincere_exceptional(comp, cA, m, rng):
    """A sincere exceptional on the component: small brute force first, then preprojectives Phi^-a p_i
    (Phi^-1 = -E^-T E, p_i = E^-T e_i), checked by q = 1 and generic End = 1."""
    from fractions import Fraction
    for kc in product(range(1, 4), repeat=len(comp)):
        kk = [0] * m
        for a, val in zip(comp, kc):
            kk[a] = val
        if qf(kk, cA) == 1 and dim_end(kk, cA, rng) == 1:
            return kk
    d = len(comp)
    pos = {a: k for k, a in enumerate(comp)}
    E = [[Fraction(int(i == j)) for j in range(d)] for i in range(d)]
    for s, h in cA:
        E[pos[s]][pos[h]] -= 1
    ET = [[E[j][i] for j in range(d)] for i in range(d)]
    M = [row[:] + [Fraction(int(i == j)) for j in range(d)] for i, row in enumerate(ET)]
    for c in range(d):
        r = next(r for r in range(c, d) if M[r][c] != 0)
        M[c], M[r] = M[r], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(d):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    ETinv = [row[d:] for row in M]
    Phiinv = [[-sum(ETinv[i][k] * E[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    best = None
    for i in range(d):
        x = [ETinv[r][i] for r in range(d)]
        for _ in range(25):
            if any(c < 0 for c in x):
                break
            if all(c > 0 for c in x):
                kk = [0] * m
                for a, val in zip(comp, x):
                    kk[a] = int(val)
                if best is None or sum(kk) < sum(best):
                    best = kk
                break
            x = [sum(Phiinv[r][k] * x[k] for k in range(d)) for r in range(d)]
    if best is not None and qf(best, cA) == 1 and dim_end(best, cA, rng) == 1:
        return best
    return None


def main(trials=120, seed=103):
    rng = random.Random(seed)
    u, v = 0, 1
    for t in range(trials):
        n, A, F, G = instance(rng)
        rest = [a for a in range(n) if a not in (u, v)]
        idx = {a: k for k, a in enumerate(rest)}
        ins_u = [s for s, h in A if h == u]
        outs_u = [h for s, h in A if s == u]
        ins_v = [s for s, h in A if h == v]
        outs_v = [h for s, h in A if s == v]
        newA = [(idx[s], idx[h]) for s, h in A if s not in (u, v) and h not in (u, v)]
        newA += [(idx[s], idx[h]) for s in ins_u for h in outs_u if h != v]
        newA += [(idx[s], idx[h]) for s in ins_v for h in outs_v if s != u]
        # u -> ... -> v paths cannot occur (u, v nonadjacent); two-paths through both need u -> v
        ex_in = {idx[s] for s in ins_u if F[s] <= 0}
        ex_out = {idx[h] for h in outs_v if G[h] <= 0}
        m = len(rest)
        adj = {a: set() for a in range(m)}
        for s, h in newA:
            adj[s].add(h)
            adj[h].add(s)
        comp = None
        for start in ex_in:
            seen, stack = {start}, [start]
            while stack:
                a = stack.pop()
                for b in adj[a]:
                    if b not in seen:
                        seen.add(b)
                        stack.append(b)
            if seen & ex_out:
                comp = sorted(seen)
                break
        assert comp is not None, ('no component meeting both bundles', n, sorted(A))
        cA = [(s, h) for s, h in newA if s in comp and h in comp]
        sinc = sincere_exceptional(comp, cA, m, rng)
        assert sinc is not None, ('no sincere exceptional found', comp, cA)
        k = [0] * n
        for a in rest:
            k[a] = sinc[idx[a]]
        k[u] = sum(k[s] for s in ins_u)
        k[v] = sum(k[h] for h in outs_v)
        Fv = sum(f * c for f, c in zip(F, k))
        Gv = sum(g * c for g, c in zip(G, k))
        assert qf(k, A) == 1 and dim_end(k, A, rng) == 1 and Fv < 0 and Gv < 0, (n, sorted(A), k, qf(k, A), Fv, Gv)
    print('%d random mixed instances (both extra sums, u out-arrow or v in-arrow, no neutral): component meeting both '
          'bundles found, sincere exceptional lifted to an exceptional with F < 0 and G < 0 in every case; OK' % trials)


if __name__ == '__main__':
    main()
