# Conjecture (for the table D): TLP(B) = transport of TLP(A) (A acyclic, = tearings of topological orders) along the
# word w with mu_w(A) = B, allowing every legal proper move (both signs, all wiggles) at each step.
import random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, tlp_classes, good, moves
from p10_check import rand_acyclic, topo_tearing_classes
seed, cnt, n, d = map(int, sys.argv[1:5]); rng = random.Random(seed); st = {'eq': 0, 'R<T': 0, 'R>T': 0, 'differ': 0}
for _ in range(cnt):
    A = rand_acyclic(rng, n); w = [rng.randrange(n) for _ in range(rng.randint(1, 5))]
    states = {(tup(A), a) for a in topo_tearing_classes(A)}; B = A
    for k in w:
        states = {s2 for (Bt, a) in states for s2 in moves(Bt, a, k)}; B = mut(B, k)
    assert all(Bt == tup(B) for Bt, _ in states)
    R = {a for _, a in states}; good.cache_clear(); T = tlp_classes(B, d)
    key = 'eq' if R == T else ('R<T' if R < T else ('R>T' if R > T else 'differ')); st[key] += 1
    if key != 'eq': print(key, A, w, B, len(R), len(T), flush=True)
print(seed, n, d, st)
