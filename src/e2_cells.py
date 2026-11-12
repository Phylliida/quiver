import sys, itertools, time
sys.path.insert(0, 'src')
from qm import *
from cells import *
n = int(sys.argv[1]); R = int(sys.argv[2]); cap = int(sys.argv[3])
N = n * (n - 1) // 2
seen_global = set(); t0 = time.time()
ncls = 0; bad = []; tot = 0; plain_exc = 0
for q in itertools.product(range(-R, R + 1), repeat=N):
    c = canon(q, n)
    if c != q or c in seen_global:
        continue
    M = mat(c, n)
    comp = {0}; st = [0]
    while st:
        v = st.pop()
        for w in range(n):
            if M[v][w] != 0 and w not in comp:
                comp.add(w); st.append(w)
    if len(comp) < n or finite_type(c, n):
        continue
    d0 = minimax(c, n, cap, limit=100000)
    m = min(d0, key=lambda x: (height(x), x))
    d0 = minimax(m, n, cap, limit=100000)
    d = minimax_cells(m, n, cap, limit=100000)
    seen_global.update(d.keys()); seen_global.update(d0.keys())
    ncls += 1; tot += len(d)
    plain_exc += sum(1 for x, p in d0.items() if p > height(x))
    ex = [(x, p) for x, p in d.items() if p > height(x)]
    if ex:
        bad.append((m, len(d), len(ex), max(ex, key=lambda xp: xp[1] - height(xp[0]))))
print('n', n, 'R', R, 'cap', cap, 'classes', ncls, 'quivers', tot, 'plain-excess quivers', plain_exc,
      'classes with cell-excess', len(bad), 'time', round(time.time() - t0, 1))
for b in bad[:30]:
    print(b)
