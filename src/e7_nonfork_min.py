# for classes with seeds max entry == R (rank 4): among non-forks with M >= lo (within cap),
# histogram of the minimum |entry| and of (number of entries with |b|<=2).
import sys, itertools, collections
sys.path.insert(0, 'src')
from qm import *
from pot import *
R, cap, lo = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
stride = int(sys.argv[4]) if len(sys.argv) > 4 else 1
n = 4
seen = set(); hist = collections.Counter(); ex = {}
cnt = 0
for q in itertools.product(range(-R, R + 1), repeat=6):
    if max(abs(x) for x in q) != R: continue
    c = canon(q, n)
    if c in seen or c != q: continue
    cnt += 1
    if cnt % stride: continue
    best = minimax_pot(c, n, mpot, cap, unlabeled=True, limit=300000)
    seen.update(x for x in best if mpot(x) == R)
    for x in best:
        if mpot(x) >= lo and not fork_points(x, n):
            mn = min(abs(v) for v in x)
            hist[mn] += 1
            if mn >= 3 and mn not in ex: ex[mn] = (x, c)
print(sorted(hist.items()))
print(ex)
