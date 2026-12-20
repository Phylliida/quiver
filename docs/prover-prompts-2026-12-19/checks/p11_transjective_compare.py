# Compare comparisons(B, order)['verdict'] (prover, p11_transjective.py) with TLP: exact (tlp_rank4) for n <= 4,
# depth-limited TLP(d) for n = 5 (a superset of TLP: verdict False on a depth-TLP class is only suspicious, verdict
# True on a non-depth-TLP class is a definite error).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tlp_classes, good
from tlp2 import tlp2_classes
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
from p10_alternating import tlp_rank4
from p11_transjective import comparisons
seed, cnt, n, d = map(int, sys.argv[1:5]); rng = random.Random(seed)
st = {'inputs': 0, 'raised_input': 0, 'classes': 0, 'T_T': 0, 'F_F': 0, 'None_T': 0, 'None_F': 0,
      'ERR_True_notTLP': 0, 'ERR_False_TLP': 0}
while st['inputs'] < cnt:
    B = rand_acyclic(rng, n, wmax=rng.choice([2, 3]))
    for _ in range(rng.randint(0, 6)): B = mut(B, rng.randrange(n))
    classes, seen = [], set()
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a in seen: continue
        seen.add(a); classes.append((a, O))
    try: comparisons(B, list(classes[0][1]))
    except ValueError: st['raised_input'] += 1; continue
    st['inputs'] += 1
    if n <= 4: T = {a for a, O in classes if tp_ok(B, list(O)) and tlp_rank4(B, list(O))}
    else: T = set(tlp2_classes(B, d))  # lookahead (NT Def 1.23), a superset of TLP
    for a, O in classes:
        st['classes'] += 1
        v = comparisons(B, list(O))['verdict']; t = a in T
        if v is True and t: st['T_T'] += 1
        elif v is False and not t: st['F_F'] += 1
        elif v is None: st['None_T' if t else 'None_F'] += 1
        elif v is True: st['ERR_True_notTLP'] += 1; print('TRUE BUT NOT TLP', B, O, flush=True)
        else: st['ERR_False_TLP'] += 1; print('FALSE BUT TLP', B, O, comparisons(B, list(O))['reason'], flush=True)
print(seed, n, d, st)
