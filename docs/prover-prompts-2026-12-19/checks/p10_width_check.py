# Check of the slot-cost drop rules in the rank-four width lemma (P10-PROOF.md, "Width lemma"):
# along the line of formal plus mutations at the first center (a -> b of weight r, names exchanged after each step),
#  (1) x_{t+1}(u) = r[x_t(u)]_+ - x_{t-1}(u) with x_t(u) = B_{u, first center at t};
#  (2) negative patterns: r >= 2: none, two adjacent negatives, or 0,-,0; r = 1: period 5;
#  (3) the cost L_s(u) (g_uv if u->v, 1-g_vu if v->u, v = slot s) is well defined over both appearances of a slot and
#      L_{s'} - L_s = -(number of marks in (s, s')), marks z = l + 3/2 for negatives at l, l+1 and z = l + 1 for 0,-,0;
#  (4) direction rules: first-center appearance: arrow to u iff z-2 < s < z for some mark z, none at equality.
import random, sys, itertools
from fractions import Fraction as F
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from tlp_orders import mut, orient
from tlp_conj2 import tp_ok
def formal_step(M, g, k):
    n = len(M); M2 = mut(M, k); g2 = {}
    for i in range(n):
        for j in range(n):
            if M2[i][j] <= 0: continue
            if i == k: g2[(i, j)] = 1 - g[(j, k)]
            elif j == k: g2[(i, j)] = -g[(k, i)]
            elif M[i][j] > 0: g2[(i, j)] = g[(i, j)]
            else:
                assert M[i][k] > 0 and M[k][j] > 0; g2[(i, j)] = g[(i, k)] + g[(k, j)]
    return M2, g2
def cost(M, g, u, v):
    if M[u][v] > 0: return g[(u, v)]
    if M[v][u] > 0: return 1 - g[(v, u)]
    return None
def run_one(M, O, a, b, T):
    n = len(M); pos = {v: i for i, v in enumerate(O)}
    g = {(i, j): int(pos[i] > pos[j]) for i in range(n) for j in range(n) if M[i][j] > 0}
    # gauge: make the central degree zero (potential shift at b)
    if g[(a, b)] == 1:
        for (i, j) in list(g):
            if j == b: g[(i, j)] -= 1
            if i == b: g[(i, j)] += 1
    ext = [u for u in range(n) if u not in (a, b)]
    first, second = a, b; xs = {u: {} for u in ext}; Lval = {u: {} for u in ext}; r = M[a][b]; bad = []
    for t in range(T):
        for u in ext:
            xs[u][t] = M[u][first]; xs[u][t - 1] = M[second][u]
            for slot, v in ((t, first), (t + 1, second)):
                c = cost(M, g, u, v)
                if c is not None:
                    if slot in Lval[u] and Lval[u][slot] != c: bad.append(('L not well defined', u, slot))
                    Lval[u][slot] = c
        M, g = formal_step(M, g, first); first, second = second, first
        assert M[first][second] == r
    for u in ext:
        x = xs[u]; ts = sorted(x)
        for t in ts:
            if t - 1 in x and t + 1 in x and x[t + 1] != r * max(x[t], 0) - x[t - 1]: bad.append(('recurrence', u, t))
        if all(v == 0 for v in x.values()): continue
        marks = []
        for t in ts:
            if x[t] < 0 and t + 1 in x and x[t + 1] < 0: marks.append(F(2 * t + 3, 2))
            if x[t] < 0 and t - 1 in x and t + 1 in x and x[t - 1] == 0 and x[t + 1] == 0: marks.append(F(t + 1))
        if r >= 2:
            negs = [t for t in ts if x[t] < 0]
            if not (len(negs) == 0 or (len(negs) == 2 and negs[1] == negs[0] + 1) or len(negs) == 1):
                if not (negs and negs[0] == ts[0]): bad.append(('pattern', u, negs))
        S = sorted(Lval[u])
        for s1, s2 in zip(S, S[1:]):
            drops = sum(1 for z in marks if s1 < z < s2)
            if Lval[u][s2] - Lval[u][s1] != -drops: bad.append(('drop', u, s1, s2, Lval[u][s1], Lval[u][s2], drops))
        for s in ts:
            if s < 1 or s > T - 3: continue
            to_u = x[s] < 0; inside = any(z - 2 < s < z for z in marks); eq = any(s == z or s == z - 2 for z in marks)
            if x[s] == 0: continue
            if eq or to_u != inside: bad.append(('direction', u, s, x[s]))
    return bad
if __name__ == '__main__':
    import mutation_acyclic as MA
    from p10_check import rand_acyclic
    seed, cnt, T = map(int, sys.argv[1:4]); rng = random.Random(seed); st = {'lines': 0, 'bad': 0, 'r': {}}
    while st['lines'] < cnt:
        B = rand_acyclic(rng, 4, wmax=rng.choice([1, 2, 3]))
        for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(4))
        Os = [O for O in itertools.permutations(range(4)) if tp_ok(B, list(O))]
        if not Os: continue
        O = rng.choice(Os)
        for a, b in itertools.permutations(range(4), 2):
            if B[a][b] <= 0: continue
            st['lines'] += 1; st['r'][B[a][b]] = st['r'].get(B[a][b], 0) + 1
            bad = run_one([row[:] for row in B], O, a, b, T)
            if bad: st['bad'] += 1; print('BAD', B, O, (a, b), bad[:3], flush=True)
    print(seed, T, st)
