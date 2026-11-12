"""Find seed orders sigma (for the pattern of a random acyclic Q0, c-vectors tracked) with G(sigma) = empty, and
verify with the exact solver objects: then at sigma every generic grid descent ends obtuse+triangular but the period
walk finds NO certificate, i.e. 'walk without certificate' DOES occur at seed orders (contradicting the descent
report's list of outcomes 'impossible at a seed order'). W(c) is not contradicted (it is about the Q1-pattern class)."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from alib import *
import mutation_acyclic as M
rng = random.Random(int(sys.argv[1])); found = 0
for trial in range(int(sys.argv[2])):
    n = rng.choice([3, 4, 4, 5]); W = rng.choice([1, 2, 3])
    B0 = rand_acyclic(n, W, rng); L = rng.randint(1, 7)
    B, C, path = random_seed(B0, L, rng)
    sig, X = seed_order(B0, C)
    U = companion(B, sig); sp = Spec(U)
    if sp.type != 'wild' or G_set(sp): continue
    # exact verification
    od = M.ExactOrder(B, sig); assert od.type == 'wild'
    w = [[C[i][sig[a]] for i in range(n)] for a in range(n)]
    eps = [1 if all(x >= 0 for x in v) else -1 for v in w]
    assert st_ok(U, eps), 'seed order fails StOk?!'
    outs = []
    for s in od.grid()[1:]:
        kind, G = M.descent(od, s, 20000, 10 ** 80)
        tri = kind == 'obtuse' and M.acyclic_from_gamma(od.U, G) is not None
        cert = M.walk(od, G, s) if tri else None
        outs.append(('tri' if tri else kind) + ('+CERT' if cert else '-nocert'))
    # does B certify at some other class?  (it must: B is mutation-acyclic)
    other = M.decide(B)
    print('B0', upper(B0), 'path', path, 'B', upper(B), 'seed order', sig, 'c-vector signs', eps)
    print('   grid outcomes at the seed order:', outs, '| solver on B:', other.answer if hasattr(other, 'answer') else other, flush=True)
    found += 1
    if found >= 4: break
