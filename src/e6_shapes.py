import sys, itertools, collections
sys.path.insert(0, 'src')
from qm import *
from pot import *
n = 4; R = int(sys.argv[1]); cap = int(sys.argv[2]); lo = int(sys.argv[3]); T = int(sys.argv[4])
def connected(q):
    M = mat(q, n); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if M[i][j] != 0 and j not in seen: seen.add(j); st.append(j)
    return len(seen) == n
def explore(c):
    seen = {c}; st = [c]
    while st:
        q = st.pop()
        for k in range(n):
            r = canon(mutate(q, k, n), n)
            if r not in seen and mpot(r) <= cap:
                seen.add(r); st.append(r)
    return seen
def shape(q):
    s = tuple((99 if x > 0 else -99) if abs(x) > T else x for x in q)
    return canon(s, n)
seen = set(); shapes = collections.Counter(); ex = {}; ncls = 0; perclass = collections.Counter()
for q in itertools.product(range(-R, R + 1), repeat=6):
    if not connected(q): continue
    c = canon(q, n)
    if c in seen: continue
    S = explore(c); seen.update(x for x in S if mpot(x) <= R); ncls += 1
    ss = set()
    for x in S:
        if mpot(x) >= lo and not fork_points(x, n):
            s = shape(x); shapes[s] += 1; ex.setdefault(s, x); ss.add(s)
    for s in ss: perclass[s] += 1
print('classes', ncls, 'distinct shapes', len(shapes), 'large nonforks', sum(shapes.values()))
for s, c in shapes.most_common(400):
    print(c, perclass[s], s, ex[s])
