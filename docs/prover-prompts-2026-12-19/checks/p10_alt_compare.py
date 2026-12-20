# Independent check of p10_alternating.py: for each ordered pair (f, s), the shortest alternating word f, s, f, ...
# after which no realization (all legal proper moves, all wiggles) ends linearly proper, by brute force.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, moves, lin_proper
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
import p10_alternating as PA
def brute(B, alpha, f, s, cap):
    states = {(tup(B), alpha)}
    if not any(lin_proper(*st) for st in states): return 0
    for L in range(1, cap + 1):
        k = f if L % 2 == 1 else s
        states = {s2 for (Bt, a) in states for s2 in moves(Bt, a, k)}
        if not states or not any(lin_proper(*st) for st in states): return L
    return None
def prover_pair(B, order, f, s):
    n = len(B); positions = {v: i for i, v in enumerate(order)}
    vertices = [f, s] + [i for i in range(n) if i not in (f, s)]
    reverse = B[f][s] < 0; sign = -1 if reverse else 1
    matrix = [[sign * B[i][j] for j in vertices] for i in vertices]
    cuts = frozenset((i, j) for i, u in enumerate(vertices) for j, v in enumerate(vertices)
                     if matrix[i][j] > 0 and (positions[u] > positions[v]) != reverse)
    return PA._first_failure(matrix, cuts)
def compare(B, order, cap, st, tag):
    n = len(B); alpha = orient(B, order)
    for f, s in itertools.permutations(range(n), 2):
        b = brute(B, alpha, f, s, cap); p = prover_pair([r[:] for r in B], order, f, s)
        ok = (b == p) or (b is None and (p is None or p > cap))
        st['pairs'] += 1
        if not ok: st['bad'] += 1; print('MISMATCH', tag, B, order, (f, s), 'brute', b, 'prover', p, flush=True)
        elif b is not None: st['fail_found'] += 1
if __name__ == '__main__':
    mode = sys.argv[1]; st = {'pairs': 0, 'bad': 0, 'fail_found': 0}
    if mode == 'family':
        for m in range(1, int(sys.argv[2]) + 1):
            B = [[0]*4 for _ in range(4)]
            def arr(i, j, w): B[i][j] = w; B[j][i] = -w
            arr(0, 1, 2); arr(1, 2, m + 1); arr(2, 0, m); arr(1, 3, m + 3); arr(3, 0, m + 2)
            compare(B, (2, 0, 1, 3), 2 * m + 12, st, 'B_%d' % m)
    else:
        seed, cnt, n, cap = map(int, sys.argv[2:6]); rng = random.Random(seed)
        for _ in range(cnt):
            B = rand_acyclic(rng, n, wmax=rng.choice([2, 3, 5]))
            for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(n))
            seen = set()
            for O in itertools.permutations(range(n)):
                a = orient(B, O)
                if a in seen: continue
                seen.add(a)
                if tp_ok(B, list(O)): compare(B, O, cap, st, 'rand')
    print(mode, sys.argv[2:], st)
