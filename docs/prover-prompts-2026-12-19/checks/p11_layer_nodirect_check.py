# Check of the prover's 7-vertex counterexample (#quiverproofs 2026-12-20): the layer theorem fails without direct
# L -> R arrows. Q: L = (0,1,2,6), P = (3,4), R = (5); unit L -> P -> R, internal unit 0->2, 1->2, 2->6, no L -> R.
# B = mu_P(Q); order (4,0,1,2,6,5,3) is LP; the given word admits no lift (all signs and wiggles retained).
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tup, moves, lin_proper
from p11_transjective import comparisons
n = 7; Q = [[0] * n for _ in range(n)]
def arr(u, v, w=1): Q[u][v], Q[v][u] = w, -w
for l in (0, 1, 2, 6):
    for u in (3, 4): arr(l, u)
for u in (3, 4): arr(u, 5)
arr(0, 2); arr(1, 2); arr(2, 6)
B = mut(mut(Q, 3), 4)
O = (4, 0, 1, 2, 6, 5, 3); a = orient(B, O)
try: wild = comparisons(B, list(O)); print('wild: yes; transjective', sorted(wild['transjective']), 'verdict', wild['verdict'])
except ValueError as e: print('comparisons:', e)
print('LP:', lin_proper(tup(B), a))
word = (5,0,5,4,5,0,1,4,1,2,4,2,0,5,0,4,5,0,6,1)
fr = {(tup(B), a)}
for t, k in enumerate(word):
    fr = {s2 for s in fr for s2 in moves(s[0], s[1], k)}
    print('step', t + 1, 'letter', k, 'classes', len(fr))
    if not fr: break
from p11_regular import word_test
print('word_test on the word:', word_test(B, list(O), list(word)), ' on the 19-letter prefix:', word_test(B, list(O), list(word[:19])))
