import sys
sys.path.insert(0, 'src')
from qm import *
from pot import *
n = 4
B = int(sys.argv[1]); m = int(sys.argv[2]); c = int(sys.argv[3])
q = (m, -1, B, -B, 1, -c)
L = line(q, 0, 1, n, 9)
print('t: h, M, quiver')
for t in sorted(L):
    print(t, height(L[t]), mpot(L[t]), L[t], 'fork' if fork_points(L[t], n) else '')
# minima of M on each side
tp = min(range(1, 10), key=lambda t: (mpot(L[t]), height(L[t])))
tm = min(range(-9, 0), key=lambda t: (mpot(L[t]), height(L[t])))
a, b = L[tp], L[tm]
print('minima at', tp, tm, a, b, 'canon equal' , canon(a, n) == canon(b, n))
for name, pot in (('h', hpot), ('M', mpot)):
    for unl in (False, True):
        tgt = canon(b, n) if unl else b
        best = minimax_pot(a, n, pot, 3 * c, unlabeled=unl, target=tgt)
        print(name, 'unlabeled' if unl else 'labelled', 'start', pot(a), 'target', pot(b),
              'pass', best.get(tgt), 'explored', len(best))
