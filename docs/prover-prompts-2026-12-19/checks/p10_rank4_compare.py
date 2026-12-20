# Compare tlp_rank4 (prover) with the depth-limited brute force TLP(d) on mutation-acyclic 4-vertex quivers.
# TLP <= TLP(d), so 'rank4 True but not in TLP(d)' is a genuine error; 'rank4 False but in TLP(d)' is re-tested deeper.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tlp_classes, good
from p10_check import rand_acyclic
import p10_alternating as PA
def check(B, d, d2, st, tag):
    good.cache_clear(); T = tlp_classes(B, d); seen = set()
    for O in itertools.permutations(range(4)):
        a = orient(B, O)
        if a in seen: continue
        seen.add(a); p = PA.tlp_rank4([r[:] for r in B], list(O)); st['classes'] += 1
        if p and a in T: st['agree_T'] += 1
        elif not p and a not in T: st['agree_F'] += 1
        elif p and a not in T: st['ERROR_rank4_true'] += 1; print('ERROR', tag, B, O, flush=True)
        else:
            good.cache_clear(); T2 = tlp_classes(B, d2)
            if a in T2: st['open_rank4_false_deep'] += 1; print('OPEN', tag, B, O, flush=True)
            else: st['agree_F_deep'] += 1
if __name__ == '__main__':
    seed, cnt, d, d2 = map(int, sys.argv[1:5]); rng = random.Random(seed)
    st = {'classes': 0, 'agree_T': 0, 'agree_F': 0, 'agree_F_deep': 0, 'ERROR_rank4_true': 0, 'open_rank4_false_deep': 0}
    for _ in range(cnt):
        B = rand_acyclic(rng, 4, wmax=rng.choice([2, 3, 5]))
        for _ in range(rng.randint(0, 6)): B = mut(B, rng.randrange(4))
        check(B, d, d2, st, 'rand')
    for m in range(1, 6):
        B = [[0]*4 for _ in range(4)]
        def arr(i, j, w): B[i][j] = w; B[j][i] = -w
        arr(0, 1, 2); arr(1, 2, m + 1); arr(2, 0, m); arr(1, 3, m + 3); arr(3, 0, m + 2)
        check(B, max(d, m + 2), max(d2, m + 3), st, 'B_%d' % m)
    print(seed, d, d2, st)
