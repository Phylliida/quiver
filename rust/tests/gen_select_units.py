"""Reference outputs of the building blocks of SELECT (mutation_acyclic.py, orders='auto') for tests/select_units.rs:
chordless_cycle_basis, winding_order, linear_extension of its orientation, and (n <= 9) the Perron rule data.
   python3 tests/gen_select_units.py > tests/data/select_units.jsonl"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
rnd = random.Random(11)
def rand_conn(n, W, p0):
    while True:
        B = M.from_upper(tuple(0 if rnd.random() < p0 else rnd.choice([-1, 1]) * rnd.randint(1, W)
                               for _ in range(n * (n - 1) // 2)), n)
        if M.is_connected(B): return B
def mutated_acyclic(n, W, p0):
    while True:
        Q = M.from_upper(tuple(0 if rnd.random() < p0 else rnd.randint(1, W) for _ in range(n * (n - 1) // 2)), n)
        if M.is_connected(Q): break
    B = Q
    for _ in range(rnd.randint(1, 8)): B = M.mutate(B, rnd.randrange(n))
    return B
quivers = []
for n, cnt in [(3, 60), (4, 80), (5, 80), (6, 60), (7, 50), (8, 40), (9, 30), (10, 20), (12, 15), (14, 12), (16, 10),
               (18, 8), (20, 6), (24, 4)]:
    for _ in range(cnt):
        W = rnd.choice([1, 1, 2, 3]); p0 = rnd.choice([0.0, 0.3, 0.5, 0.7, 0.85])
        quivers.append(rand_conn(n, W, p0) if rnd.random() < 0.5 else mutated_acyclic(n, W, p0))
def emit(**d): print(json.dumps(d))
for B in quivers:
    n = len(B); u = list(M.upper(B))
    emit(fn='basis', u=u, out=M.chordless_cycle_basis(B))
    lam0 = M.winding_order(B)
    emit(fn='wind', u=u, out=None if lam0 is None else list(lam0))
    if lam0 is None: continue
    O0 = M.orientation(B, lam0); le = M.linear_extension(n, O0)
    emit(fn='linext', u=u, out=list(le))
    if n > 9: continue
    M.ExactOrder._spec_cache.clear(); M.ExactOrder._grid_cache.clear()
    od0 = M.ExactOrder(B, le, dominance=False)
    out = [od0.type]
    if od0.type == 'wild':
        for z, tag in ((0, '+'), (1, '-')):
            s = [od0.R.sign(p) for p in M.perron_vectors(od0)[z]]
            row = [s]
            if 0 not in s:
                O = frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)
                k = M.flip_potential(B, O0, O)
                row.append(None if k is None else list(k))
                if k is not None:
                    o = M.linear_extension(n, O); od = M.ExactOrder(B, o, dominance=False)
                    row.append(list(o)); row.append(M.sign_test(od, od.lp if z == 0 else od.lm))
            out.append(row)
    emit(fn='perron', u=u, out=out)
