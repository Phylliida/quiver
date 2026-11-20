import sys; sys.path.insert(0, '.'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from user_v2_sim import *
import mutation_acyclic as MA
def triangle(x, y, z):  # 1->2 (x), 2->3 (y), 3->1 (z)
    return [[0, x, -z], [-x, 0, y], [z, -y, 0]]
cases = [("FN Q (not mutation-acyclic)", MA.from_upper([1, 2, -2, 0, -2, 2])),
         ("FN Q' (mutation-acyclic)", MA.from_upper([-1, 2, 0, 0, -2, -2]))]
for t in [(2, 2, 2), (3, 3, 3), (3, 3, 4), (3, 4, 5), (4, 4, 4), (2, 3, 3)]:
    x, y, z = t; cyc = min(t) >= 2 and x*x + y*y + z*z - x*y*z <= 4
    cases.append(("triangle %s (%s)" % (t, "mutation-CYCLIC" if cyc else "mutation-acyclic"), triangle(*t)))
for name, B in cases:
    n = len(B)
    classes = MA.lambda_classes(B)
    print("=== %s; |Lambda classes| = %d" % (name, len(classes)))
    for order in classes:
        U = companion(B, order)
        res = user_run(U)
        if 'error' in res: print("  order", order, "->", res['error']); continue
        line = "  order %s: user says %s; obtuse=%s tri=%s steps=%d" % (order, res['R_acyclic'], res['obtuse'], res['tri'] is not None, len(res['steps']))
        cr = cert_report(U, res['C'])
        line += "; certificate: %s" % ("YES m=%d" % cr['m'] if cr['certified'] else "none")
        print(line)
