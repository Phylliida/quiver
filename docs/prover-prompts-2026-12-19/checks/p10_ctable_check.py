# Direct check of the rank-four frozen-pair table C (P10-PROOF.md, "Full recognition on at most four vertices"):
# reference g = degrees of the given order; for each pair i, j freeze them, walk the alternating line of the other
# two vertices in both directions (formal plus), impose the length-1/2 path tests with endpoints i, j, and set
#   -C_ji <= p_i - p_j <= C_ij.
# Checks: width C_ij + C_ji >= 1, triangle inequalities, and TLP (tlp_rank4) <=> all C_ij >= 0 (p = 0 feasible).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
from p10_width_check import formal_step
import p10_alternating as PA
def tests(M, g, i, j, others):
    lo, hi = -10**9, 10**9
    def seg(u, w):   # signed degree of traversing u -- w from u to w; direction flag
        if M[u][w] > 0: return g[(u, w)], 1
        if M[w][u] > 0: return -g[(w, u)], -1
        return None
    paths = [[i, j]] + [[i, v, j] for v in others]
    for P in paths:
        parts = [seg(P[t], P[t + 1]) for t in range(len(P) - 1)]
        if any(x is None for x in parts): continue
        G = sum(x[0] for x in parts); dirs = {x[1] for x in parts}
        if dirs == {1}: l, h = G - 1, G
        elif dirs == {-1}: l, h = G, G + 1
        else: l, h = G - 1, G + 1
        lo, hi = max(lo, l), min(hi, h)
    return lo, hi
def table(B, O, T):
    n = len(B); pos = {v: k for k, v in enumerate(O)}
    g0 = {(i, j): int(pos[i] > pos[j]) for i in range(n) for j in range(n) if B[i][j] > 0}
    C = {}
    for i, j in itertools.combinations(range(n), 2):
        others = [v for v in range(n) if v not in (i, j)]
        lo, hi = -10**9, 10**9
        for start in (others, others[::-1]):
            M, g = [r[:] for r in B], dict(g0)
            for t in range(T):
                l, h = tests(M, g, i, j, others); lo, hi = max(lo, l), min(hi, h)
                M, g = formal_step(M, g, start[t % 2])
        C[(i, j)], C[(j, i)] = hi, -lo
    return C
def connected(B, i, j):
    n = len(B); seen = {i}; st = [i]
    while st:
        u = st.pop()
        for v in range(n):
            if B[u][v] and v not in seen: seen.add(v); st.append(v)
    return j in seen
if __name__ == '__main__':
    seed, cnt, T = map(int, sys.argv[1:4]); rng = random.Random(seed)
    st = {'classes': 0, 'width_bad': 0, 'tri_bad': 0, 'agree': 0, 'disagree': 0}
    for _ in range(cnt):
        B = rand_acyclic(rng, 4, wmax=rng.choice([1, 2, 3]))
        for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(4))
        seen = set()
        for O in itertools.permutations(range(4)):
            if not tp_ok(B, list(O)): continue
            C = table(B, O, T); st['classes'] += 1
            for i, j in itertools.permutations(range(4), 2):
                if C[(i, j)] + C[(j, i)] < 1: st['width_bad'] += 1; print('WIDTH', B, O, (i, j), C[(i, j)], C[(j, i)], flush=True)
            for i, j, k in itertools.permutations(range(4), 3):
                if C[(i, j)] > C[(i, k)] + C[(k, j)]: st['tri_bad'] += 1; print('TRI', B, O, (i, j, k), flush=True)
            mine = all(C[(i, j)] >= 0 for i, j in itertools.permutations(range(4), 2))
            prov = PA.tlp_rank4([r[:] for r in B], list(O))
            if mine == prov: st['agree'] += 1
            else: st['disagree'] += 1; print('DIS', B, O, mine, prov, flush=True)
    print(seed, T, st)
