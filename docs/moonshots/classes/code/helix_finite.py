"""exhaustive helix-hypothesis test in finite type (c has finite order h, so |i| <= h covers all powers)."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from transport import *
from test_transport import helix_basis
import mutation_acyclic as M
def order_of(c):
    n = len(c); P = c; k = 1
    while P != I_(n) and k < 200: P = mm(P, c); k += 1
    return k
ex = {'A3 path 0->1->2': M.from_upper((1, 0, 1)), 'A4 path': M.from_upper((1, 0, 0, 1, 0, 1)),
      'D4 star': M.from_upper((1, 1, 1, 0, 0, 0)), 'cyclic triangle (A3)': [[0, 1, -1], [-1, 0, 1], [1, -1, 0]],
      'oriented 4-cycle (D4)': [[0, 1, 0, -1], [-1, 0, 1, 0], [0, -1, 0, 1], [1, 0, -1, 0]],
      'A5 path': M.from_upper((1,0,0,0,1,0,0,1,0,1))}
for name, B in ex.items():
    lam0 = find_lambda(B); cls = flip_class(B, lam0); X0 = vcomp(B, cls[0]['O']); c = vcox(X0); h = order_of(c)
    res = []
    for r in cls:
        hb = helix_basis(X0, c, vcomp(B, r['O']), h)
        res.append((r['lam'], r['k'], hb is not None))
    fails = [x for x in res if not x[2]]
    print(name, 'order of c', h, 'classes', len(cls), 'helix basis exists for', len(cls) - len(fails), '; first failing class', fails[0][:2] if fails else None)
