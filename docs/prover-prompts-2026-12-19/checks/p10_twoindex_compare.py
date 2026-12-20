# Independent check of all_two_index_words (p10_alternating.py): brute force over every word in {f, s}^L, L <= d,
# for every unordered pair {f, s}; a word fails if no realization by legal proper moves ends linearly proper.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from tlp_orders import mut, tup, orient, moves, lin_proper
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
import p10_alternating as PA
def brute_fail(B, alpha, d):
    n = len(B)
    for f, s in itertools.combinations(range(n), 2):
        stack = [(frozenset({(tup(B), alpha)}), 0)]
        while stack:
            states, L = stack.pop()
            if not states or not any(lin_proper(*st) for st in states): return (f, s, L)
            if L < d:
                for k in (f, s):
                    stack.append((frozenset(s2 for (Bt, a) in states for s2 in moves(Bt, a, k)), L + 1))
    return None
def run(inputs, d, tag):
    st = {'classes': 0, 'agree_true': 0, 'agree_false': 0, 'prover_false_brute_none': 0, 'BUG_prover_true_brute_fail': 0}
    for B in inputs:
        n = len(B); seen = set()
        for O in itertools.permutations(range(n)):
            a = orient(B, O)
            if a in seen: continue
            seen.add(a)
            if not tp_ok(B, list(O)): continue
            st['classes'] += 1
            p = PA.all_two_index_words([r[:] for r in B], list(O)); b = brute_fail(B, a, d)
            if p and b is None: st['agree_true'] += 1
            elif not p and b is not None: st['agree_false'] += 1
            elif not p and b is None: st['prover_false_brute_none'] += 1; print('DEEPER?', tag, B, O, flush=True)
            else: st['BUG_prover_true_brute_fail'] += 1; print('BUG', tag, B, O, b, flush=True)
    print(tag, 'd=%d' % d, st, flush=True)
if __name__ == '__main__':
    import mutation_acyclic as M
    mode = sys.argv[1]; d = int(sys.argv[2])
    if mode == 'rand':
        seed, cnt, n = map(int, sys.argv[3:6]); rng = random.Random(seed); ins = []
        for _ in range(cnt):
            B = rand_acyclic(rng, n, wmax=rng.choice([2, 3, 5]))
            for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(n))
            ins.append(B)
        run(ins, d, 'rand%d' % n)
    else:
        seed, cnt = map(int, sys.argv[3:5]); rng = random.Random(seed); ins = []
        while len(ins) < cnt:
            k = rng.choice([2, 3]); n = k + 2; B = [[0]*n for _ in range(n)]
            def arr(i, j, w): B[i][j] = w; B[j][i] = -w
            arr(0, 1, 2)
            for u in range(2, n):
                p = rng.randint(1, 12); q = p + rng.randint(1, 3); arr(1, u, q); arr(u, 0, p)
            if str(M.decide(B)).startswith('Result(YES'): ins.append(B)
        run(ins, d, 'genfamily-MA')
