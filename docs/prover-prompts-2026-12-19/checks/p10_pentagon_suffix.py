# Numerical test of the pentagon common-continuation claim: a -> b of weight 1; M = endpoint classes of (a, b),
# N = endpoint classes of (b, a, b) after exchanging a, b (same matrix B1). For random suffixes w: if some class in M
# and some class in N each realize w to a linearly proper endpoint (lookahead), then some class in M ∩ N does.
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, moves, lin_proper
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
from p10_pentagon_check import run, swap_cls
def realizes(Bt, c, w):
    st = {(Bt, c)}
    for k in w:
        st = {s for (B_, a_) in st for s in moves(B_, a_, k)}
        if not st: return False
    return any(lin_proper(*s) for s in st)
if __name__ == '__main__':
    seed, cnt, n, maxw = map(int, sys.argv[1:5]); rng = random.Random(seed)
    st = {'cases': 0, 'tests': 0, 'both_succeed': 0, 'common_ok': 0, 'FAIL': 0}
    while st['cases'] < cnt:
        B = rand_acyclic(rng, n, wmax=rng.choice([1, 2]))
        for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(n))
        pairs = [(a, b) for a in range(n) for b in range(n) if B[a][b] == 1]
        Os = [O for O in itertools.permutations(range(n)) if tp_ok(B, list(O))]
        if not pairs or not Os: continue
        a, b = rng.choice(pairs); O = rng.choice(Os); alpha = orient(B, O)
        S1 = run(B, alpha, (a, b)); S2 = run(B, alpha, (b, a, b))
        if not S1 or not S2: continue
        st['cases'] += 1
        B1 = next(iter(S1))[0]
        M = {c for _, c in S1}; N = {swap_cls(c, a, b) for _, c in S2}
        for L in range(0, maxw + 1):
            for w in itertools.product(range(n), repeat=L):
                st['tests'] += 1
                if any(realizes(B1, c, w) for c in M) and any(realizes(B1, c, w) for c in N):
                    st['both_succeed'] += 1
                    if any(realizes(B1, c, w) for c in M & N): st['common_ok'] += 1
                    else: st['FAIL'] += 1; print('FAIL', B, O, (a, b), w, flush=True)
    print(seed, n, maxw, st)
