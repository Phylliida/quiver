# Independent check of p10_projection.py: after each letter of random words (with backtracking), the set of classes
# encoded by (degrees, bounds) must equal the brute-force set of reachable (matrix, orientation) states (tlp_orders.moves),
# stalls must coincide, and accepts() must equal "some reachable state is linearly proper".
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, moves, lin_proper
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
from p10_projection import Projection
def decode(P):
    n = len(P.matrix); out = set()
    for rest in itertools.product(range(-n, n + 1), repeat=n - 1):
        p = (0,) + rest
        if any(p[i] - p[j] > P.bounds[i][j] for i in range(n) for j in range(n)): continue
        cls = set(); ok = True
        for i in range(n):
            for j in range(n):
                if P.matrix[i][j] > 0:
                    d = P.degrees[i][j] + p[j] - p[i]
                    if d == 0: cls.add((i, j))
                    elif d == 1: cls.add((j, i))
                    else: ok = False
        if ok: out.add(frozenset(cls))
    return out
seed, cnt, n, L = map(int, sys.argv[1:5]); rng = random.Random(seed)
st = {'steps': 0, 'set_eq': 0, 'set_ne': 0, 'stall_eq': 0, 'stall_ne': 0, 'acc_eq': 0, 'acc_ne': 0}
done = 0
while done < cnt:
    B = rand_acyclic(rng, n, wmax=rng.choice([1, 2, 3]))
    for _ in range(rng.randint(0, 5)): B = mut(B, rng.randrange(n))
    Os = [O for O in itertools.permutations(range(n)) if tp_ok(B, list(O))]
    if not Os: continue
    O = rng.choice(Os); done += 1
    P = Projection.start(B, list(O)); states = {(tup(B), orient(B, O))}
    w = []
    for _ in range(L):
        k = rng.randrange(n) if not w or rng.random() < 0.7 else w[-1]   # backtracking sometimes
        w.append(k)
        P2 = P.step(k); states2 = {s for (Bt, a) in states for s in moves(Bt, a, k)}
        st['steps'] += 1
        if (P2 is None) != (not states2): st['stall_ne'] += 1; print('STALL MISMATCH', B, O, w, flush=True); break
        st['stall_eq'] += 1
        if P2 is None: break
        P, states = P2, states2
        mats = {s[0] for s in states}; assert mats == {tup(P.matrix)}
        bf = {s[1] for s in states}; pr = decode(P)
        if bf == pr: st['set_eq'] += 1
        else: st['set_ne'] += 1; print('SET MISMATCH', B, O, w, len(bf), len(pr), flush=True); break
        a1 = P.accepts(); a2 = any(lin_proper(*s) for s in states)
        st['acc_eq' if a1 == a2 else 'acc_ne'] += 1
        if a1 != a2: print('ACC MISMATCH', B, O, w, a1, a2, flush=True)
print(seed, n, L, st)
