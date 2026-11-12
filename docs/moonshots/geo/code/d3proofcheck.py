"""Check the proof of Theorem G3 on ball dumps: for every node X with d=3 (exact) and every closer i,
Y = mu_i X (d=2); for EVERY decomposition Y = mu_j mu_k A (A acyclic, j != k): i != j, and if i = k then
D2(b) applies (b=|A_jk|>=2, or b=1 and j not sink/source of A), never D2(c); and mu_i keeps a max entry of Y.
Also: G'' at d=2 nodes for away moves (keep), SK(1) at d<=2 nodes, and every d=2 node has a decomposition."""
import sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import load, mutate, Mx, acyclic_on
n = int(sys.argv[1]); paths = sys.argv[2:]
V = list(range(n)); cnt = Counter(); ex = {}
def note(k, v):
    cnt[k] += 1
    if k not in ex: ex[k] = v
def keeps(Z, Y):
    m = Mx(Z); return any(abs(Z[p][q]) == m and abs(Y[p][q]) >= m for p in V for q in V if p < q)
def decomps(Y):
    out = []
    for j in V:
        W = mutate(Y, j)
        for k in V:
            if k != j and acyclic_on(mutate(W, k), V): out.append((j, k, mutate(W, k)))
    return out
for (path, seed, Rdone, d, B, nd) in load(paths, n, maxd=3):
    if d == 0 or d > Rdone - 1: continue
    away = [x for x in V if nd[x] == d + 1]
    if d <= 2:
        cnt['nodes d<=2'] += 1
        if not acyclic_on(B, away): note('SK1 fail d<=2', B)
        for x in away:
            cnt['away moves d<=2'] += 1
            if not keeps(B, mutate(B, x)): note("G'' fail d<=2", (B, x))
        if d == 2 and not decomps(B): note('d=2 without decomposition', B)
    if d == 3:
        cnt['nodes d=3'] += 1
        for i in V:
            if nd[i] != 2: continue
            Y = mutate(B, i); cnt['closer pairs d=3'] += 1
            if not keeps(Y, B): note('keep fail', (B, i))
            if Mx(Y) > Mx(B): note('G fail', (B, i))
            for (j, k, A) in decomps(Y):
                cnt['decomps'] += 1
                if i == j: note('i=j (impossible)', (B, i, j, k))
                elif i == k:
                    b = abs(A[j][k]); ss = all(A[j][x] >= 0 for x in V) or all(A[j][x] <= 0 for x in V)
                    if b >= 2 or (b == 1 and not ss): cnt['case (b)'] += 1
                    else: note('case (c) reached (impossible)', (B, i, j, k))
                else: cnt['case (a)'] += 1
for k in sorted(cnt): print(k, cnt[k], ex.get(k, '') if 'fail' in k or 'impossible' in k or 'without' in k else '')
