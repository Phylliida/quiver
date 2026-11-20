import sys, random; sys.path.insert(0, '.'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from user_v2_sim import *
import mutation_acyclic as MA, numpy as np
def dom(U):
    c = [[-x for x in row] for row in mat_mul(inv_unitri(U), T(U))]; return max(np.roots(charpoly(c)), key=abs)
random.seed(11); tried = 0; st = dict(orders=0, err=0, falseYES_pos=0, falseYES_neg=0, NO=0); ex = []
while tried < 60:
    b = [random.randint(-3, 3) for _ in range(6)]; B = MA.from_upper(b)
    if MA.is_acyclic(B) or not MA.is_connected(B): continue
    if MA.decide(B).answer != 'NO': continue
    tried += 1
    for o in MA.lambda_classes(B):
        U = companion(B, o); r = user_run(U, max_steps=500); st['orders'] += 1
        if 'error' in r: st['err'] += 1; continue
        if r['R_acyclic']:
            d = dom(U)
            if abs(d.imag) < 1e-9 and d.real > 0: st['falseYES_pos'] += 1; ex.append((b, o))
            else: st['falseYES_neg'] += 1
        else: st['NO'] += 1
print(st); print("positive-rho false YES examples:", ex[:6])
