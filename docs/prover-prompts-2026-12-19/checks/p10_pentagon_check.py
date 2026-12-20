# Check of the weight-one pentagon comparison (P10-PROOF.md, last section): for a -> b of weight 1, routes (a,b) and
# (b,a,b) followed by exchanging a, b give the same labelled matrix; if both routes have lifts, their endpoint class
# sets intersect. Brute force via tlp_orders.moves (independent of p10_projection).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, moves
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
def run(B, alpha, word):
    st = {(tup(B), alpha)}
    for k in word: st = {s for (Bt, a) in st for s in moves(Bt, a, k)}
    return st
def swap_cls(c, a, b):
    sw = lambda v: b if v == a else (a if v == b else v)
    return frozenset((sw(i), sw(j)) for i, j in c)
if __name__ == '__main__':
    seed, cnt, n = map(int, sys.argv[1:4]); rng = random.Random(seed)
    st = {'cases': 0, 'both': 0, 'intersect': 0, 'EMPTY_INTERSECTION': 0, 'matrix_mismatch': 0, 'M_strictly_bigger': 0, 'N_strictly_bigger': 0}
    while st['cases'] < cnt:
        B = rand_acyclic(rng, n, wmax=rng.choice([1, 2]))
        for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(n))
        pairs = [(a, b) for a in range(n) for b in range(n) if B[a][b] == 1]
        if not pairs: continue
        a, b = rng.choice(pairs)
        Os = [O for O in itertools.permutations(range(n)) if tp_ok(B, list(O))]
        if not Os: continue
        O = rng.choice(Os); alpha = orient(B, O); st['cases'] += 1
        S1 = run(B, alpha, (a, b)); S2 = run(B, alpha, (b, a, b))
        B1 = B
        for k in (a, b): B1 = mut(B1, k)
        B2 = B
        for k in (b, a, b): B2 = mut(B2, k)
        sw = lambda v: b if v == a else (a if v == b else v)
        if [[B2[sw(i)][sw(j)] for j in range(n)] for i in range(n)] != B1: st['matrix_mismatch'] += 1; continue
        if not S1 or not S2: continue
        st['both'] += 1
        M = {c for _, c in S1}; N = {swap_cls(c, a, b) for _, c in S2}
        if M & N: st['intersect'] += 1
        else: st['EMPTY_INTERSECTION'] += 1; print('EMPTY', B, O, (a, b), flush=True)
        if M > N: st['M_strictly_bigger'] += 1
        if N > M: st['N_strictly_bigger'] += 1
    print(seed, n, st)
