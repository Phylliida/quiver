"""Census of large non-forks in rank 4. args: R cap lo [stride]
signature = (canonical small-pair pattern, (#nonfork nbrs with M down, flat, up))"""
import sys, itertools
from collections import Counter
sys.path.insert(0, 'src')
from qm import *
from pot import mpot
n = 4
R = int(sys.argv[1]); cap = int(sys.argv[2]); lo = int(sys.argv[3])
stride = int(sys.argv[4]) if len(sys.argv) > 4 else 1
_, _, _, perms = tables(n)
def smallpat(q):
    lab = [abs(x) if abs(x) <= 2 else 9 for x in q]
    return min(tuple(lab[p] for (p, s) in row) for row in perms)
def connected(q):
    M = mat(q, n); seen = {0}; st = [0]
    while st:
        v = st.pop()
        for w in range(n):
            if M[v][w] != 0 and w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == n
seen = set(); hist = Counter(); ex = {}
cnt = 0; nclass = 0
for q in itertools.product(range(-R, R + 1), repeat=6):
    if q[0] > 0 or mpot(q) != R or canon(q, n) != q or not connected(q): continue
    cnt += 1
    if cnt % stride: continue
    if q in seen or fork_points(q, n): continue
    nclass += 1
    seen.add(q); st = [q]
    while st:
        x = st.pop()
        mx = mpot(x)
        d = [0, 0, 0]
        for k in range(n):
            y = mutate(x, k, n)
            if fork_points(y, n): continue
            my = mpot(y)
            d[0 if my < mx else 1 if my == mx else 2] += 1
            if my <= cap:
                c = canon(y, n)
                if c not in seen:
                    seen.add(c); st.append(c)
        if mx >= lo:
            sig = (smallpat(x), tuple(d))
            hist[sig] += 1
            ex.setdefault(sig, x)
print('R', R, 'cap', cap, 'lo', lo, 'forkless components started', nclass, 'nonforks seen', len(seen))
pats = Counter()
for (p, d), c in hist.items(): pats[p] += c
for p, c in pats.most_common():
    print('pattern', p, c)
    for (pp, d), cc in sorted(hist.items(), key=lambda t: -t[1]):
        if pp == p: print('     deg(down,flat,up)', d, cc, 'e.g.', ex[(pp, d)])
