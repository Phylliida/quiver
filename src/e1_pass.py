import sys, itertools, time
sys.path.insert(0, 'src')
from qm import *
n = int(sys.argv[1]); R = int(sys.argv[2]); cap = int(sys.argv[3])
maxseeds = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
N = n * (n - 1) // 2
seen_global = set()
rows = []
t0 = time.time()
cnt = 0
for q in itertools.product(range(-R, R + 1), repeat=N):
    c = canon(q, n)
    if c != q or c in seen_global:
        continue
    # connected only
    M = mat(c, n)
    comp = {0}; st = [0]
    while st:
        v = st.pop()
        for w in range(n):
            if M[v][w] != 0 and w not in comp:
                comp.add(w); st.append(w)
    if len(comp) < n:
        continue
    d = minimax(c, n, cap, limit=200000)
    m = min(d, key=lambda x: (height(x), x))
    if m != c:
        d = minimax(m, n, cap, limit=200000)
    seen_global.update(d.keys())
    worst = max(d.items(), key=lambda kv: (kv[1] / max(1, height(kv[0])), kv[1]))
    nonfork = sum(1 for x in d if not fork_points(x, n))
    nexc = sum(1 for x, p in d.items() if p > height(x))
    rows.append((worst[1] / max(1, height(worst[0])), len(d), nonfork, nexc, height(m), m, worst))
    cnt += 1
    if cnt >= maxseeds:
        break
rows.sort(key=lambda r: -r[0])
print('classes (within cap):', len(rows), 'time', round(time.time() - t0, 1))
print('ratio  size nonfork nexc hmin  root  worst(quiver,pass)')
for r in rows[:25]:
    print('%.3f %6d %6d %5d %3d  %s  %s' % r)
import collections
hist = collections.Counter(round(r[0], 2) for r in rows)
print('ratio histogram:', sorted(hist.items()))
