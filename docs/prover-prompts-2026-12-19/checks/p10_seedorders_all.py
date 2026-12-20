# Conjecture: TLP classes of a mutation-acyclic B = seed-order classes of B over all acyclic initial seeds.
# For each word w (length <= D) with A = mu_w(B) acyclic (labels kept), take A as initial seed (Euler matrix in a
# topological order), mutate back along reversed w with principal coefficients, and collect the seed-order classes
# (positive c-vectors first, Gram C^T E C upper unitriangular, sign condition) at B.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tlp_classes, good, orient
from p10_seedmove_check import mutX, seed_classes
from p10_check import rand_acyclic
def is_acyclic(A):
    n = len(A); indeg = [sum(1 for i in range(n) if A[i][j] > 0) for j in range(n)]; L = [j for j in range(n) if indeg[j] == 0]; c = 0
    while L:
        v = L.pop(); c += 1
        for j in range(n):
            if A[v][j] > 0:
                indeg[j] -= 1
                if indeg[j] == 0: L.append(j)
    return c == n
def euler(A):
    n = len(A); return [[1 if i == j else (-A[i][j] if A[i][j] > 0 else 0) for j in range(n)] for i in range(n)]
def all_seed_classes(B, D):
    n = len(B); out = set(); seen = {}
    frontier = [((), [r[:] for r in B])]
    for L in range(D + 1):
        nf = []
        for w, A in frontier:
            if is_acyclic(A):
                E = euler(A); X = [r[:] for r in A] + [[int(i == j) for j in range(n)] for i in range(n)]
                for k in reversed(w): X = mutX(X, k, n)
                assert [r[:] for r in X[:n]] == B
                out |= seed_classes(E, X, n)[0]
            if L < D:
                for k in range(n):
                    if w and w[-1] == k: continue
                    A2 = mut(A, k); key = (str(A2))
                    nf.append((w + (k,), A2))
        frontier = nf
    return out
if __name__ == '__main__':
    seed, cnt, n, D, d = map(int, sys.argv[1:6]); rng = random.Random(seed); st = {'eq': 0, 'S<T': 0, 'S>T': 0, 'differ': 0}
    for _ in range(cnt):
        B = rand_acyclic(rng, n)
        for _ in range(rng.randint(0, 4)): B = mut(B, rng.randrange(n))
        good.cache_clear(); T = tlp_classes(B, d); S = all_seed_classes(B, D)
        k = 'eq' if S == T else ('S<T' if S < T else ('S>T' if S > T else 'differ')); st[k] += 1
        if k != 'eq': print(k, B, len(S), len(T), flush=True)
    print(seed, n, D, d, st)
