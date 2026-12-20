# Independent test of the prover's type A criterion, written from its #quiverproofs statement:
# triangulation of an N-gon, quiver on diagonals, in triangle a<b<c arrows ab -> ac -> bc -> ab (between diagonals),
# reference g = 1 only on bc -> ab. For an order, d = g + Δp; lift T(a,b) = (b, a+N) with p(Tx) = p(x) + 1.
# Claim: TLP iff p is weakly increasing for the coordinatewise order on all lifted diagonals.
import itertools, random, sys
TLP_MODE = sys.argv[5] if len(sys.argv) > 5 else 'online'
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import orient, tlp_classes, good
from tlp_conj2 import tp_ok
def triangulation(N, rng):
    diags, tris = [], []
    def split(poly):
        if len(poly) == 3: tris.append(tuple(sorted(poly))); return
        i, j = sorted(rng.sample(range(len(poly)), 2))
        if j - i < 2 or (i == 0 and j == len(poly) - 1): return split(poly)
        diags.append(tuple(sorted((poly[i], poly[j])))); split(poly[i:j + 1]); split(poly[j:] + poly[:i + 1])
    split(list(range(N)))
    return sorted(diags), tris
def quiver(N, diags, tris):
    idx = {d: k for k, d in enumerate(diags)}; n = len(diags); B = [[0] * n for _ in range(n)]; g = {}
    for a, b, c in tris:
        ab, ac, bc = (a, b), (a, c), (b, c)
        for (x, y, gx) in ((ab, ac, 0), (ac, bc, 0), (bc, ab, 1)):
            if x in idx and y in idx:
                B[idx[x]][idx[y]] += 1; B[idx[y]][idx[x]] -= 1; g[(idx[x], idx[y])] = gx
    return B, g
def potentials(B, g, O):
    n = len(B); pos = {v: i for i, v in enumerate(O)}; p = {0: 0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j in p: continue
            if B[i][j] > 0: p[j] = p[i] + int(pos[i] > pos[j]) - g[(i, j)]; st.append(j)
            elif B[j][i] > 0: p[j] = p[i] - (int(pos[j] > pos[i]) - g[(j, i)]); st.append(j)
    return p
def criterion(N, diags, B, g, O):
    p = potentials(B, g, O)
    lifted = []
    for k, (a, b) in enumerate(diags):
        x, h = (a, b), p[k]
        for _ in range(4): x, h = (x[1], x[0] + N), h + 1
        for m in range(10):   # T^4 .. T^13 of the base (covers several windows)
            lifted.append((x, h)); x, h = (x[1], x[0] + N), h + 1
    for (x, hx), (y, hy) in itertools.product(lifted, lifted):
        if x[0] <= y[0] and x[1] <= y[1] and hx > hy: return False
    return True
if __name__ == '__main__':
    seed, cnt, N, d = map(int, sys.argv[1:5]); rng = random.Random(seed)
    st = {'triangulations': 0, 'classes': 0, 'agree_T': 0, 'agree_F': 0, 'crit_T_tlp_F': 0, 'crit_F_tlp_T': 0}
    for _ in range(cnt):
        diags, tris = triangulation(N, rng); B, g = quiver(N, diags, tris); n = len(diags)
        if n < 2: continue
        st['triangulations'] += 1; good.cache_clear(); T = tlp_classes(B, d) if TLP_MODE == 'online' else __import__('tlp2').tlp2_classes(B, d); seen = set()
        for O in itertools.permutations(range(n)):
            a = orient(B, O)
            if a in seen or not tp_ok(B, list(O)): continue
            seen.add(a); st['classes'] += 1
            c = criterion(N, diags, B, g, O); t = a in T
            if c and t: st['agree_T'] += 1
            elif not c and not t: st['agree_F'] += 1
            elif c: st['crit_T_tlp_F'] += 1; print('CRIT T, TLP F', diags, O, flush=True)
            else: st['crit_F_tlp_T'] += 1; print('CRIT F, TLP T', diags, O, flush=True)
    print(seed, N, d, st)
