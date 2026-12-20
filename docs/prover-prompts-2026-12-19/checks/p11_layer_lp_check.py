# Check of the prover's stronger claim (#quiverproofs 2026-12-20): for B = mu_P(Q), Q with layers L -> P -> R, all
# three cross incidences complete and positive (direct L -> R multiplicities >= 2), P independent, acyclic internal
# arrows allowed within L and within R, every linearly proper order of B is TLP.
# n = 4: exact TLP (tlp_rank4); n = 5: lookahead depth-d TLP (a superset of TLP).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tup, lin_proper
from tlp_conj2 import tp_ok
from p10_alternating import tlp_rank4
from tlp2 import tlp2
def family(rng, L, P, R, internal, dmin=2):
    n = L + P + R; B = [[0] * n for _ in range(n)]
    Ls, Ps, Rs = list(range(L)), list(range(L, L + P)), list(range(L + P, n))
    def arr(u, v, w): B[u][v], B[v][u] = w, -w
    for a in Ls:
        for p in Ps: arr(a, p, rng.randint(1, 2))
        for r in Rs: arr(a, r, rng.randint(dmin, 3))
    for p in Ps:
        for r in Rs: arr(p, r, rng.randint(1, 2))
    if internal:
        for S in (Ls, Rs):
            for u, v in itertools.combinations(S, 2):
                if rng.random() < 0.6: arr(u, v, rng.randint(1, 2))
    for p in Ps: B = mut(B, p)
    return B
if __name__ == '__main__':
    seed, cnt, d = map(int, sys.argv[1:4]); rng = random.Random(seed)
    dmin = int(sys.argv[4]) if len(sys.argv) > 4 else 2  # minimal direct L -> R multiplicity
    from p11_transjective import comparisons
    st = {'nonwild': 0, 'inputs': 0, 'classes': 0, 'LP': 0, 'LP_TLP': 0, 'LP_NOT_TLP': 0, 'notLP_TLP': 0}
    shapes = [(1, 2, 1), (1, 1, 2), (2, 1, 1), (1, 2, 2), (2, 2, 1), (1, 3, 1), (2, 1, 2)]
    while st['inputs'] < cnt:
        L, P, R = rng.choice(shapes); B = family(rng, L, P, R, rng.random() < 0.6, dmin); n = len(B)
        try: comparisons(B, list(range(n)))
        except ValueError: st['nonwild'] += 1; continue
        st['inputs'] += 1; seen = set()
        for O in itertools.permutations(range(n)):
            a = orient(B, O)
            if a in seen: continue
            seen.add(a); st['classes'] += 1
            lp = lin_proper(tup(B), a)
            t = (tp_ok(B, list(O)) and tlp_rank4(B, list(O))) if n <= 4 else tlp2(B, a, d)
            if lp:
                st['LP'] += 1
                if t: st['LP_TLP'] += 1
                else: st['LP_NOT_TLP'] += 1; print('LP BUT NOT TLP', (L, P, R), B, O, flush=True)
            elif t: st['notLP_TLP'] += 1
    print(seed, d, dmin, st)
