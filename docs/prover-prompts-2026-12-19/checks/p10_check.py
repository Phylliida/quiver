# Checks for the P10 answers.
# (1) acyclic B: TLP classes (depth d) == wiggle classes of tearings of topological orders of B.
# (2) L2 construction: for every wiggle class (acyclic orientation of K_B) with the totally proper windings on
#     chordless cycles and no two consecutive backward arrows, the graph G' (class orientation + z->x for each 2-path
#     x->y->z with exactly one backward arrow) is acyclic, and a linear extension is a tearing of a vertex-proper
#     cyclic ordering in the class.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tlp_classes, good, cut_classes
from tlp_conj import proper_cyclic, chordless_cycles
from tlp_conj2 import tp_ok
def rand_acyclic(rng, n, p=0.6, wmax=3):
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p: w = rng.randint(1, wmax); B[i][j], B[j][i] = w, -w
        seen = {0}; st = [0]
        while st:
            i = st.pop()
            for j in range(n):
                if B[i][j] and j not in seen: seen.add(j); st.append(j)
        if len(seen) == n:
            perm = list(range(n)); rng.shuffle(perm)
            return [[B[perm[i]][perm[j]] for j in range(n)] for i in range(n)]
def topo_tearing_classes(B):
    n = len(B); out = set()
    for O in itertools.permutations(range(n)):
        pos = {v: p for p, v in enumerate(O)}
        if all(pos[i] < pos[j] for i in range(n) for j in range(n) if B[i][j] > 0):
            out |= cut_classes(list(O), B)
    return out
def classes(B):
    n = len(B); out = {}
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a not in out: out[a] = O
    return out
def l2_ok(B, alpha, O):
    n = len(B); pos = {v: p for p, v in enumerate(O)}
    back = lambda x, y: B[x][y] > 0 and pos[y] < pos[x]      # arrow x->y going backward in the order
    # no two consecutive backward arrows
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if B[x][y] > 0 and B[y][z] > 0 and back(x, y) and back(y, z): return None
    if not tp_ok(B, list(O)): return None
    edges = set(alpha)
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if x != z and B[x][y] > 0 and B[y][z] > 0 and back(x, y) + back(y, z) == 1: edges.add((z, x))
    # topological sort
    indeg = {v: 0 for v in range(n)}
    for a, b in edges: indeg[b] += 1
    L = [v for v in range(n) if indeg[v] == 0]; order = []
    while L:
        v = L.pop(); order.append(v)
        for a, b in edges:
            if a == v:
                indeg[b] -= 1
                if indeg[b] == 0: L.append(b)
    if len(order) < n: return False
    return orient(B, tuple(order)) == alpha and proper_cyclic(B, order) and tp_ok(B, order)
if __name__ == '__main__':
    mode, seed, cnt, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    if mode == 'acyclic':
        d = int(sys.argv[5]); st = {'eq': 0, 'ne': 0}
        for _ in range(cnt):
            B = rand_acyclic(rng, n); good.cache_clear()
            T = tlp_classes(B, d); P = topo_tearing_classes(B)
            st['eq' if T == P else 'ne'] += 1
            if T != P: print('NE', B, len(T), len(P), 'T<P' if T < P else ('T>P' if T > P else 'differ'), flush=True)
        print('acyclic', seed, n, d, st)
    else:
        st = {'cases': 0, 'fail': 0}
        for _ in range(cnt):
            B = rand_acyclic(rng, n)
            for _ in range(rng.randint(0, 6)): B = mut(B, rng.randrange(n))
            for alpha, O in classes(B).items():
                r = l2_ok(B, alpha, O)
                if r is None: continue
                st['cases'] += 1
                if not r: st['fail'] += 1; print('FAIL', B, sorted(alpha), flush=True)
        print('L2', seed, n, st)
