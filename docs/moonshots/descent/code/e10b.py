import sys, json
from fractions import Fraction
sys.path.insert(0, "/home/bepis/math/quiver-mutation"); import mutation_acyclic as M
B = M.from_upper([-1, -1, 0, -2, 0, 0, 2, 2, -2, 2])
for o in [(1, 3, 4, 2, 0), (1, 4, 2, 3, 0)]:
    od = M.ExactOrder(B, list(o)); grid = od.grid(); outs = []
    extra = [Fraction(p, q) for p, q in [(3, 2), (5, 3), (7, 4), (9, 5), (11, 7), (13, 8), (17, 10), (19, 12), (23, 13), (29, 17), (31, 19), (37, 21)]]
    sq = {g * g for g in grid}
    for s in extra:
        if s * s in sq: continue
        kind, G = M.descent(od, s, 3000, 10 ** 60); outs.append((str(s), kind))
        if kind == 'obtuse': outs[-1] = (str(s), 'obtuse', bool(M.walk(od, G, s)))
    print(o, outs, flush=True)
