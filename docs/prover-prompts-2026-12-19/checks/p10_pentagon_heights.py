# Independent check of the pentagon height formulas (P10-PROOF.md, last section), written from the statement only:
# sign-tracked brute force (s = 0 plus, 1 minus); short route (a, b) lift (s1, s2) -> heights (h0 + s1, h1 + s2);
# long route (b, a, b) lift (s1, s2, s3), then exchange a, b -> heights (h1 - 1 + s1 + s3, h0 + s2); with h0 = 0,
# h1 = d_ab (central reference degree 0). Checks: (i) heights -> labelled endpoint class is a well-defined injective
# map on both routes jointly; (ii) M ∩ N != ∅ and M ∩ N = {M : h3 <= h0 + 1} = {N : h2 >= h1} when both are nonempty.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, reps, plus_ok, minus_ok
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
def signed_moves(Bt, alpha, i):
    B = [list(r) for r in Bt]; res = set()
    for O in reps(Bt, alpha):
        j = plus_ok(B, O, i)
        if j is not None:
            L = [v for v in O if v != i]; q = L.index(j) + 1 if j != i else O.index(i); L.insert(q, i)
            B2 = mut(B, i); res.add((0, tup(B2), orient(B2, L)))
        j = minus_ok(B, O, i)
        if j is not None:
            L = [v for v in O if v != i]; q = L.index(j) if j != i else O.index(i); L.insert(q, i)
            B2 = mut(B, i); res.add((1, tup(B2), orient(B2, L)))
    return res
def lifts(B, alpha, word):
    st = {((), tup(B), alpha)}
    for k in word:
        st = {(s + (sg,), B2, a2) for (s, Bt, a) in st for (sg, B2, a2) in signed_moves(Bt, a, k)}
    return st
seed, cnt, n = map(int, sys.argv[1:4]); rng = random.Random(seed)
st = {'cases': 0, 'both': 0, 'map_bad': 0, 'inj_bad': 0, 'empty_int': 0, 'id1_bad': 0, 'id2_bad': 0}
while st['cases'] < cnt:
    B = rand_acyclic(rng, n, wmax=rng.choice([1, 2]))
    for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(n))
    pairs = [(a, b) for a in range(n) for b in range(n) if B[a][b] == 1]
    Os = [O for O in itertools.permutations(range(n)) if tp_ok(B, list(O))]
    if not pairs or not Os: continue
    a, b = rng.choice(pairs); O = rng.choice(Os); alpha = orient(B, O); st['cases'] += 1
    pos = {v: i for i, v in enumerate(O)}; h0 = 0; h1 = int(pos[a] > pos[b])
    sw = lambda v: b if v == a else (a if v == b else v)
    S = lifts(B, alpha, (a, b)); Lg = lifts(B, alpha, (b, a, b))
    if not S or not Lg: continue
    st['both'] += 1
    hmap = {}
    for (s, Bt, c) in S: hmap.setdefault((h0 + s[0], h1 + s[1]), set()).add(c)
    for (s, Bt, c) in Lg:
        hmap.setdefault((h1 - 1 + s[0] + s[2], h0 + s[1]), set()).add(frozenset((sw(i), sw(j)) for i, j in c))
    if any(len(v) != 1 for v in hmap.values()): st['map_bad'] += 1; print('MAP', B, O, (a, b), flush=True); continue
    if len({next(iter(v)) for v in hmap.values()}) != len(hmap): st['inj_bad'] += 1; print('INJ', B, O, (a, b), flush=True)
    M = {(h0 + s[0], h1 + s[1]) for (s, _, _) in S}; N = {(h1 - 1 + s[0] + s[2], h0 + s[1]) for (s, _, _) in Lg}
    I = M & N
    if not I: st['empty_int'] += 1; print('EMPTY', B, O, (a, b), flush=True)
    if I != {x for x in M if x[1] <= h0 + 1}: st['id1_bad'] += 1; print('ID1', B, O, (a, b), M, N, flush=True)
    if I != {x for x in N if x[0] >= h1}: st['id2_bad'] += 1; print('ID2', B, O, (a, b), M, N, flush=True)
print(seed, n, st)
