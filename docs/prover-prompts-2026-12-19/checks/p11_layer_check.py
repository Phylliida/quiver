# Check of the prover's layered-family claim (#quiverproofs 2026-12-20): Q with layers L -> P -> R, all incidences
# positive, P independent, every direct L -> R multiplicity >= 2; B = mu_P(Q) (each p in P mutated once). Claim:
# conditions 1-3 of P11-TRANSJECTIVE decide TLP for B, so every order with comparisons(...) verdict None is TLP
# (verdict True/False already correct). n = 4: exact TLP (tlp_rank4); n = 5: lookahead depth-d TLP (superset).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient
from tlp_conj2 import tp_ok
from p10_alternating import tlp_rank4
from tlp2 import tlp2
from p11_transjective import comparisons
def family(rng, L, P, R):
    n = L + P + R; B = [[0] * n for _ in range(n)]
    Ls, Ps, Rs = range(L), range(L, L + P), range(L + P, n)
    for a in Ls:
        for p in Ps: w = rng.randint(1, 2); B[a][p], B[p][a] = w, -w
        for r in Rs: w = rng.randint(2, 3); B[a][r], B[r][a] = w, -w
    for p in Ps:
        for r in Rs: w = rng.randint(1, 2); B[p][r], B[r][p] = w, -w
    for p in Ps: B = mut(B, p)
    return B
if __name__ == '__main__':
    seed, cnt, d = map(int, sys.argv[1:4]); rng = random.Random(seed)
    st = {'inputs': 0, 'nonwild': 0, 'classes': 0, 'None': 0, 'None_TLP': 0, 'NONE_NOT_TLP': 0, 'T_ok': 0, 'F_ok': 0, 'ERR': 0}
    shapes = [(1, 2, 1), (1, 1, 2), (2, 1, 1), (1, 2, 2), (2, 2, 1), (1, 3, 1), (2, 1, 2)]
    while st['inputs'] < cnt:
        L, P, R = rng.choice(shapes); B = family(rng, L, P, R); n = len(B)
        try: comparisons(B, list(range(n)))
        except ValueError: st['nonwild'] += 1; continue
        st['inputs'] += 1; seen = set()
        for O in itertools.permutations(range(n)):
            a = orient(B, O)
            if a in seen: continue
            seen.add(a); st['classes'] += 1
            v = comparisons(B, list(O))['verdict']
            t = (tp_ok(B, list(O)) and tlp_rank4(B, list(O))) if n <= 4 else tlp2(B, a, d)
            if v is None:
                st['None'] += 1
                if t: st['None_TLP'] += 1
                else: st['NONE_NOT_TLP'] += 1; print('NONE BUT NOT TLP', (L, P, R), B, O, flush=True)
            elif v == t: st['T_ok' if t else 'F_ok'] += 1
            else: st['ERR'] += 1; print('VERDICT ERR', v, t, B, O, flush=True)
    print(seed, d, st)
