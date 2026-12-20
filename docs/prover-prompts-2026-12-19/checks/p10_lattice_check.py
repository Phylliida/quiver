# Consequence of the difference-polytope proposition (P10-PROOF.md, last sections): in potential coordinates the TLP
# classes (here: depth-limited TLP(d), itself a finite intersection over words) are closed under pointwise min and
# max of potentials (for every relative shift). Checks consistency of potentials and the lattice property.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tlp_classes, good
from p10_check import rand_acyclic
def degrees(B, alpha):
    n = len(B); return {(i, j): (0 if (i, j) in alpha else 1) for i in range(n) for j in range(n) if B[i][j] > 0}
def potentials(B, alpha, g):
    n = len(B); d = degrees(B, alpha); p = {0: 0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j in p: continue
            if B[i][j] > 0: p[j] = p[i] + d[(i, j)] - g[(i, j)]; st.append(j)
            elif B[j][i] > 0: p[j] = p[i] - (d[(j, i)] - g[(j, i)]); st.append(j)
    for (i, j) in d:
        if d[(i, j)] - g[(i, j)] != p[j] - p[i]: return None
    return tuple(p[v] for v in range(n))
seed, cnt, n, d = map(int, sys.argv[1:5]); rng = random.Random(seed); st = {'inputs': 0, 'pairs': 0, 'bad': 0, 'incons': 0}
for _ in range(cnt):
    B = rand_acyclic(rng, n)
    for _ in range(rng.randint(0, 4)): B = mut(B, rng.randrange(n))
    good.cache_clear(); T = list(tlp_classes(B, d)); g = degrees(B, T[0])
    P = []
    for a in T:
        p = potentials(B, a, g)
        if p is None: st['incons'] += 1; print('INCONSISTENT', B, flush=True); break
        P.append(p)
    norm = lambda p: tuple(x - p[0] for x in p)
    S = {norm(p) for p in P}; st['inputs'] += 1
    for p, q in itertools.product(P, P):
        for c in range(-n, n + 1):
            q2 = tuple(x + c for x in q)
            for r in (tuple(map(min, p, q2)), tuple(map(max, p, q2))):
                st['pairs'] += 1
                if norm(r) not in S:
                    # r must give degrees in {0,1}; if not, it is outside even the order set, which a difference
                    # polytope cannot produce from two members either, so this is a genuine failure
                    st['bad'] += 1; print('NOT CLOSED', B, p, q2, r, flush=True); break
print(seed, n, d, st)
