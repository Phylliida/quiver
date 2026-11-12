"""Reference outputs of the building blocks of orders='auto' in mutation_acyclic.py, for tests/auto_units.rs.
   python3 tests/gen_auto_units.py > tests/data/auto_units.jsonl"""
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
rnd = random.Random(5)
def rand_quiver(n, W, mode):
    if mode == 0:                                   # mutated connected acyclic quiver
        while True:
            Q = M.from_upper(tuple(rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), n)
            if M.is_connected(Q): break
        B = Q
        for _ in range(rnd.randint(1, 6)): B = M.mutate(B, rnd.randrange(n))
        return B
    p0 = rnd.choice([0.0, 0.3, 0.5, 0.7])
    return M.from_upper(tuple(0 if rnd.random() < p0 else rnd.choice([-1, 1]) * rnd.randint(1, W) for _ in range(n * (n - 1) // 2)), n)
def emit(**d): print(json.dumps(d))
quivers = []
for n, W, cnt in [(3, 4, 60), (4, 2, 80), (4, 4, 60), (5, 1, 60), (5, 2, 60), (5, 3, 30), (6, 1, 40), (6, 2, 30), (7, 1, 25),
                  (8, 1, 15), (9, 1, 12), (10, 1, 8), (11, 1, 4)]:
    for _ in range(cnt): quivers.append(rand_quiver(n, W, rnd.randrange(2)))
# forks: complete quivers with weights >= 2 (and their mutations)
for _ in range(60):
    n = rnd.choice([3, 4, 5]); B = M.from_upper(tuple(rnd.choice([-1, 1]) * rnd.randint(2, 5) for _ in range(n * (n - 1) // 2)), n)
    quivers.append(B)
for B in quivers:
    n = len(B); u = list(M.upper(B))
    emit(fn='vortex', u=u, out=M.vortex_filter(B))
    s = M.subquiver_filter(B, (3,)); emit(fn='sub3', u=u, out=None if s is None else [list(s[0]), s[1]])
    emit(fn='fork', u=u, out=M.fork_point(B))
    cy = M.combinatorial_yes(B); emit(fn='comb', u=u, out=None if cy is None else [cy[0], M.upper(cy[1])])
    emit(fn='cycles', u=u, out=M.chordless_cycles(B))
    if M.is_connected(B) and n <= 11:
        cls = M.lambda_classes(B); emit(fn='classes', u=u, out=[list(o) for o in cls])
        if n <= 7 and cls:
            M.ExactOrder._spec_cache.clear(); M.ExactOrder._grid_cache.clear()
            gs = []
            for o in cls[:12]:
                od = M.ExactOrder(B, o)
                gs.append([list(o), od.type, M.g_set_nonempty(od) if od.type == 'wild' else None])
            emit(fn='gset', u=u, out=gs)
        if n <= 5:
            for o in ([list(cls[0])] if cls else []) + [rnd.sample(range(n), n)]:
                f = M.ExactOrder(B, o).f
                c = M.coxeter_candidates(f)
                emit(fn='cand', u=u, f=f, out=None if c is None else [list(t) for t in c])
    if n in (5, 6) and rnd.random() < 0.5:
        M.ExactOrder._spec_cache.clear(); M.ExactOrder._grid_cache.clear()
        s = M.subquiver_filter(B, (4,)); emit(fn='sub4', u=u, out=None if s is None else [list(s[0]), s[1]])
# Coxeter polynomials of acyclic quivers (candidates must contain the quiver up to the filter's normal form)
for _ in range(80):
    n = rnd.choice([3, 4, 5]); W = rnd.choice([1, 2, 3])
    while True:
        Q = M.from_upper(tuple(rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), n)
        if M.is_connected(Q): break
    f = M.ExactOrder(Q, list(range(n))).f
    c = M.coxeter_candidates(f); emit(fn='cand', u=list(M.upper(Q)), f=f, out=None if c is None else [list(t) for t in c])
