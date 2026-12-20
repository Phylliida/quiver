# Check of the sink lemma (P10-PROOF.md, "Placing a sink last"): for a sink b of a mutation-acyclic matrix, some seed
# order (from an acyclic initial seed, principal coefficients) has every arrow into b uncut, i.e. b can be last.
import random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut
from p10_check import rand_acyclic
from p10_seedorders_all import all_seed_classes
seed, cnt, n, D = map(int, sys.argv[1:5]); rng = random.Random(seed); st = {'sinks': 0, 'ok': 0, 'NOT_FOUND': 0}
while st['sinks'] < cnt:
    B = rand_acyclic(rng, n, wmax=rng.choice([1, 2, 3]))
    for _ in range(rng.randint(1, 6)): B = mut(B, rng.randrange(n))
    sinks = [b for b in range(n) if all(B[b][j] <= 0 for j in range(n)) and any(B[i][b] > 0 for i in range(n))]
    if not sinks: continue
    S = all_seed_classes(B, D)
    for b in sinks:
        st['sinks'] += 1
        if any(all((i, b) in c for i in range(n) if B[i][b] > 0) for c in S): st['ok'] += 1
        else: st['NOT_FOUND'] += 1; print('NOT FOUND (depth-limited)', B, b, flush=True)
print(seed, n, D, st)
