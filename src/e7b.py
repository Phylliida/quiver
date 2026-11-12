import sys, itertools, collections
sys.path.insert(0, 'src')
from qm import *
from pot import *
R, cap = int(sys.argv[1]), int(sys.argv[2])
stride = int(sys.argv[3]) if len(sys.argv) > 3 else 1
n = 4
seen = set(); top = []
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
        if min(abs(v) for v in x) >= 3 and not fork_points(x, n):
            top.append((mpot(x), x, c))
top.sort(reverse=True)
print(len(top)); 
for t in top[:12]: print(t)
