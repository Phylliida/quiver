# Compare word_test(B, order, word) (prover, p11_regular.py) with brute force: does the word admit a lift
# (proper moves with any signs, wiggles) from the order ending linearly proper? (tlp_orders.moves / lin_proper,
# lookahead over the whole word.) Random wild mutation-acyclic B, random orders with the prescribed windings,
# random words.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, moves, lin_proper
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
from p11_regular import word_test
from p11_transjective import comparisons
def brute(B, alpha, word):
    fr = {(tup(B), alpha)}
    for k in word:
        fr = {s2 for s in fr for s2 in moves(s[0], s[1], k)}
        if not fr: return False
    return any(lin_proper(*s) for s in fr)
seed, cnt, n, L = map(int, sys.argv[1:5]); rng = random.Random(seed)
st = {'none_orders': 0, 'none_tests': 0, 'none_agree': 0, 'inputs': 0, 'raised': 0, 'tests': 0, 'agree_T': 0, 'agree_F': 0, 'ERR_T': 0, 'ERR_F': 0}
while st['inputs'] < cnt:
    B = rand_acyclic(rng, n, wmax=rng.choice([2, 3]))
    for _ in range(rng.randint(0, 6)): B = mut(B, rng.randrange(n))
    Os, seen = [], set()
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a in seen or not tp_ok(B, list(O)): continue
        seen.add(a); Os.append((a, O))
    if not Os: continue
    try: word_test(B, list(Os[0][1]), []); comparisons(B, list(Os[0][1]))
    except ValueError: st['raised'] += 1; continue
    st['inputs'] += 1
    for a, O in Os:
        isnone = comparisons(B, list(O))['verdict'] is None
        st['none_orders'] += isnone
        for _ in range(12 if not isnone else 60):
            w = [rng.randrange(n) for _ in range(rng.randint(0, L))]
            st['tests'] += 1
            c = word_test(B, list(O), w); t = brute(B, a, w)
            st['none_tests'] += isnone
            if c == t: st['agree_T' if t else 'agree_F'] += 1; st['none_agree'] += isnone
            elif c: st['ERR_T'] += 1; print('PROVER T, BRUTE F', B, O, w, flush=True)
            else: st['ERR_F'] += 1; print('PROVER F, BRUTE T', B, O, w, flush=True)
print(seed, n, L, st)
