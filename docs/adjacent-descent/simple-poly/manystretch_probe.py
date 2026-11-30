import sys, json, time
sys.path.insert(0,'/home/bepis/math/quiver-mutation/docs/adjacent-descent/simple-poly')
import multi_stretch as MS
from accel_descent import *
for ins in MS.gen(seed=99, rs=(12, 24, 48), js=(8, 16), reps=1):
    if ins['meta']['seed'] not in ('K2x3', 'K2-v-K2', 'K2-A2~'): continue
    B = ins['B']; n = len(B)
    if max(abs(x).bit_length() for r in B for x in r) > 20000: print(ins['id'], 'skip X>20000'); continue
    od = M.ExactOrder(B, tuple(range(n)))
    if od.type != 'wild': print(ins['id'], 'type', od.type); continue
    for mode in ('a', 'ab'):
        t = time.time(); out, e = descend(od, mode, 1, cap_time=100)
        print('%-28s X=%5d stretches=%2d %s %s macros=%d euclid=%d ff=%d plain=%d t=%.2fs' % (ins['id'], max(abs(x).bit_length() for r in B for x in r), ins['meta']['stretches'], mode, out, e.macros, e.n_euclid, e.n_ff, e.plain, time.time() - t), flush=True)
