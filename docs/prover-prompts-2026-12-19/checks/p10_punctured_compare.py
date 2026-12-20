# Compare tlp_type_d (prover, p10_punctured.py) with brute-force TLP(d) on random type D_n quivers
# (random mutations of a randomly oriented D_n Dynkin quiver, random relabelling).
import itertools, random, sys
TLP_MODE = sys.argv[5] if len(sys.argv) > 5 else 'online'
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tlp_classes, good
from p10_punctured import tlp_type_d
seed, cnt, n, d = map(int, sys.argv[1:5]); rng = random.Random(seed)
st = {'quivers': 0, 'classes': 0, 'agree_T': 0, 'agree_F': 0, 'ERR_T': 0, 'ERR_F': 0, 'raised': 0}
for _ in range(cnt):
    B = [[0] * n for _ in range(n)]
    edges = [(i, i + 1) for i in range(n - 2)] + [(n - 3, n - 1)]      # D_n: path 0..n-2 plus fork at n-3
    for i, j in edges:
        s = rng.choice([1, -1]); B[i][j] = s; B[j][i] = -s
    for _ in range(rng.randint(0, 3 * n)): B = mut(B, rng.randrange(n))
    perm = list(range(n)); rng.shuffle(perm); B = [[B[perm[i]][perm[j]] for j in range(n)] for i in range(n)]
    st['quivers'] += 1; good.cache_clear(); T = tlp_classes(B, d) if TLP_MODE == 'online' else __import__('tlp2').tlp2_classes(B, d); seen = set()
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a in seen: continue
        seen.add(a); st['classes'] += 1
        try: c = tlp_type_d([r[:] for r in B], list(O))
        except ValueError as e: st['raised'] += 1; print('RAISED', B, O, e, flush=True); continue
        t = a in T
        if c == t: st['agree_T' if t else 'agree_F'] += 1
        elif c: st['ERR_T'] += 1; print('PROVER T, TLP F', B, O, flush=True)
        else: st['ERR_F'] += 1; print('PROVER F, TLP T', B, O, flush=True)
print(seed, n, d, st)
