import sys, itertools, time
sys.path.insert(0, 'src')
from qm import *
from pot import *
n = int(sys.argv[1]); R = int(sys.argv[2]); cap = int(sys.argv[3])
maxseeds = 10**9
MINM = int(sys.argv[4]) if len(sys.argv) > 4 else 0
npairs = n * (n - 1) // 2
def connected(q):
    M = mat(q, n); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if M[i][j] != 0 and j not in seen: seen.add(j); st.append(j)
    return len(seen) == n
seen = set(); ncls = 0; tot = 0; bad = []; t0 = time.time()
for q in itertools.product(range(-R, R + 1), repeat=npairs):
    if not connected(q): continue
    if MINM and max(abs(x) for x in q) < MINM: continue
    c = canon(q, n)
    if c in seen: continue
    best = minimax_pot(c, n, mpot, cap, unlabeled=True, limit=400000)
    root = min(best, key=lambda x: (mpot(x), height(x), x))
    if root != c:
        best = minimax_pot(root, n, mpot, cap, unlabeled=True, limit=400000)
    seen.update(x for x in best if mpot(x) <= R)
    ncls += 1; tot += len(best)
    ex = [(best[x] - mpot(x), x) for x in best if best[x] > mpot(x)]
    if ex:
        w = max(ex)
        bad.append((len(ex), w, root, len(best)))
    if ncls >= maxseeds: break
print('classes', ncls, 'quivers', tot, 'classes with M-excess', len(bad), 'time', round(time.time() - t0))
bad.sort(key=lambda b: -b[1][0])
for b in bad[:12]:
    print('  nexcess', b[0], 'worst', b[1], 'M', mpot(b[1][1]), 'root', b[2], 'size', b[3])
