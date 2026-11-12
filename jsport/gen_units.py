# Unit references for building blocks of orders='auto' that the end-to-end sets reach rarely:
#   python3 gen_units.py > ref/units.jsonl ;  node units.js ref/units.jsonl
# coxeter_candidates (late filter, n <= 5), late_filters (4-vertex subquivers decided recursively, n >= 5),
# lambda_classes (n >= 9: pruned insertion + flips), winding_order, chordless_cycle_basis, canonical_form (as a
# partition: equal iff isomorphic), finite_search.
import sys, json, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
rnd = random.Random(11)
def rq(n, w, p0=0.4):
    while True:
        B = M.from_upper(tuple(0 if rnd.random() < p0 else rnd.choice([x for x in range(-w, w + 1) if x]) for _ in range(n * (n - 1) // 2)), n)
        if M.is_connected(B): return B
def out(fn, inp, res): print(json.dumps(dict(fn=fn, inp=inp, out=res)))
# coxeter_candidates on Coxeter polynomials of random rank 3..5 quivers and of acyclic quivers (non-empty answers)
for t in range(160):
    n = 3 + t % 3; B = rq(n, 2 if t % 2 else 3)
    if t % 4 == 0:                                          # an acyclic quiver: its own polynomial has candidates
        B = M.from_upper(tuple(abs(x) for x in M.upper(B)), n)
    f = M.fl_adjugate(M.coxeter(M.companion(B, list(range(n)))))[0]
    c = M.coxeter_candidates(f, node_budget=20000)
    out('coxeter_candidates', dict(f=f, budget=20000), None if c is None else [list(x) for x in c])
# late_filters at n = 5, 6 (subquiver_filter(B, (4,)) decides 4-vertex subquivers with decide('auto'))
for t in range(40):
    n = 5 + t % 2; B = rq(n, 2)
    f = M.fl_adjugate(M.coxeter(M.companion(B, list(range(n)))))[0]
    M.ExactOrder._spec_cache.clear(); M.ExactOrder._grid_cache.clear()
    out('late_filters', dict(B=B, f=f), M.late_filters(B, f))
# lambda_classes for n = 9..11 (not brute force), winding_order and chordless_cycle_basis for n = 3..14
for t in range(30):
    n = 9 + t % 3; B = rq(n, 2, 0.6)
    out('lambda_classes', dict(B=B), [list(o) for o in M.lambda_classes(B)])
for t in range(300):
    n = 3 + t % 12; B = rq(n, 3, 0.5 if n < 8 else 0.7)
    w = M.winding_order(B)
    out('winding_order', dict(B=B), None if w is None else list(w))
    out('chordless_cycle_basis', dict(B=B), M.chordless_cycle_basis(B))
# canonical forms: a quiver, a random relabelling of it, and a mutation of it (|b| <= 2)
for t in range(100):
    n = 4 + t % 5; B = rq(n, 2, 0.5); p = list(range(n)); rnd.shuffle(p)
    P = [[B[p[i]][p[j]] for j in range(n)] for i in range(n)]; C = M.mutate(B, rnd.randrange(n))
    out('canonical_form', dict(Bs=[B, P, C]), [M.canonical_form(X) == M.canonical_form(B) for X in (B, P, C)])
# finite search on mutated Dynkin / affine quivers with |b| <= 2 (paths must agree)
for t in range(40):
    n = 4 + t % 4; B = M.from_upper(tuple(rnd.choice([0, 0, 1, -1]) if j > i + 1 else rnd.choice([1, -1]) for i in range(n) for j in range(i + 1, n)), n)
    for _ in range(4): B = M.mutate(B, rnd.randrange(n))
    if max(abs(x) for r in B for x in r) > 2: continue
    fs = M.finite_search(B)
    out('finite_search', dict(B=B), None if fs is None else [fs[0], fs[1]])
