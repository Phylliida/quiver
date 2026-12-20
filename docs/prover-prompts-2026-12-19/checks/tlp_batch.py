# Random test of Conjecture T on mutation-acyclic quivers: TLP classes (depth d) vs tearings of proper cyclic orders.
import random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tlp_classes, good
from tlp_conj import predicted
from tlp_conj2 import predicted2
seed, cnt, n, d = map(int, sys.argv[1:5])
rng = random.Random(seed); stats = {'equal': 0, 'T<P': 0, 'T>P': 0, 'differ': 0}; maxT = 0
for _ in range(cnt):
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.6: w = rng.randint(1, 3); B[i][j], B[j][i] = w, -w
        seen = {0}; st = [0]
        while st:
            i = st.pop()
            for j in range(n):
                if B[i][j] and j not in seen: seen.add(j); st.append(j)
        if len(seen) == n: break
    for _ in range(rng.randint(0, 4)): B = mut(B, rng.randrange(n))
    good.cache_clear()
    T = tlp_classes(B, d); P = predicted(B); P2 = predicted2(B)
    if not T <= P2: print("NOT IN P2", B, flush=True); stats.setdefault("notP2", 0); stats["notP2"] += 1
    k = 'equal' if T == P else ('T<P' if T < P else ('T>P' if T > P else 'differ'))
    stats[k] += 1; maxT = max(maxT, len(T))
    if k != 'equal': print('MISMATCH', k, B, len(T), len(P), flush=True)
print(seed, n, d, stats, 'max TLP classes', maxT)
