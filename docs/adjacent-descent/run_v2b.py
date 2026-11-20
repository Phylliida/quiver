import sys, random; sys.path.insert(0, '.'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from user_v2_sim import *
import mutation_acyclic as MA
def triangle(x, y, z): return [[0, x, -z], [-x, 0, y], [z, -y, 0]]
for t in [(3, 3, 3), (3, 3, 4), (3, 4, 5), (4, 4, 4), (2, 3, 3)]:
    x, y, z = t; cyc = min(t) >= 2 and x*x + y*y + z*z - x*y*z <= 4
    B = triangle(*t); print("=== triangle", t, "CYCLIC" if cyc else "acyclic")
    for order in MA.lambda_classes(B):
        U = companion(B, order); res = user_run(U)
        if 'error' in res: print("  ", order, res['error']); continue
        cr = cert_report(U, res['C'])
        print("  ", order, "user:", res['R_acyclic'], "obtuse:", res['obtuse'], "tri:", res['tri'] is not None, "cert:", cr['certified'], "steps:", len(res['steps']))
# rank-4 random NO instances (decided by mutation_acyclic.py)
random.seed(11); stats = {}; examples = {}
tried = 0
while tried < 60:
    b = [random.randint(-3, 3) for _ in range(6)]; B = MA.from_upper(b)
    if MA.is_acyclic(B) or not MA.is_connected(B): continue
    r = MA.decide(B)
    if r.answer != 'NO': continue
    tried += 1
    for order in MA.lambda_classes(B):
        U = companion(B, order); res = user_run(U, max_steps=500)
        if 'error' in res: key = 'error:' + res['error'][:20]
        else: key = ('userYES' if res['R_acyclic'] else 'userNO') + ('/obtuse' if res['obtuse'] else '/notobtuse') + ('/tri' if res['tri'] is not None else '')
        stats[key] = stats.get(key, 0) + 1
        if key.startswith('userYES') and key not in examples: examples[key] = (b, order)
print("rank-4 NO instances:", tried, "orders:", stats)
for k, v in examples.items(): print("  example", k, v)
