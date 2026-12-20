# Compare tlp_affine_d (prover, p10_affine_d.py) with brute-force TLP(d) on random affine type D quivers:
# random mutations of a randomly oriented D~_{n-1} tree (n vertices: path of n-3 vertices, two leaves at each end;
# n = 5: star with four leaves), random relabelling.
import itertools, random, sys
TLP_MODE = sys.argv[5] if len(sys.argv) > 5 else 'online'
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tlp_classes, good
from p10_affine_d import tlp_affine_d
def dtilde(n):
    # D~_{n-1}: a path of n-4 vertices with two leaves at each end (n = 5: one centre with four leaves)
    p = list(range(n - 4)); e = [(p[i], p[i + 1]) for i in range(len(p) - 1)]
    return e + [(p[0], n - 4), (p[0], n - 3), (p[-1], n - 2), (p[-1], n - 1)]
if __name__ != '__main__': raise SystemExit
seed, cnt, n, d = map(int, sys.argv[1:5]); rng = random.Random(seed)
st = {'quivers': 0, 'classes': 0, 'agree_T': 0, 'agree_F': 0, 'ERR_T': 0, 'ERR_F': 0, 'raised': 0}
for _ in range(cnt):
    B = [[0] * n for _ in range(n)]
    for i, j in dtilde(n):
        s = rng.choice([1, -1]); B[i][j] = s; B[j][i] = -s
    for _ in range(rng.randint(0, 3 * n)): B = mut(B, rng.randrange(n))
    perm = list(range(n)); rng.shuffle(perm); B = [[B[perm[i]][perm[j]] for j in range(n)] for i in range(n)]
    st['quivers'] += 1; good.cache_clear(); T = tlp_classes(B, d) if TLP_MODE == 'online' else __import__('tlp2').tlp2_classes(B, d); seen = set()
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a in seen: continue
        seen.add(a); st['classes'] += 1
        try: c = tlp_affine_d([r[:] for r in B], list(O))
        except ValueError as e: st['raised'] += 1; print('RAISED', B, O, e, flush=True); continue
        t = a in T
        if c == t: st['agree_T' if t else 'agree_F'] += 1
        elif c: st['ERR_T'] += 1; print('PROVER T, TLP F', B, O, flush=True)
        else: st['ERR_F'] += 1; print('PROVER F, TLP T', B, O, flush=True)
print(seed, n, d, st)
