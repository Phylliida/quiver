"""Coordinator check (NOT a proof) of astraprover's rank-3 written full-twist fold theorem.
(a) the Artin class (no rotation) of 121212 is the stated list of 8 words;
(b) for each word and cut X|Y: Y ≡ 12·Y' or X ≡ X'·21 except at the 4 stated exceptions;
(c) the explicit digit segments of the two exceptional chains are Artin equivalences;
(d) theorem instances: for context words V on {1,2}, from V1 X1 1 Y1 (rank 4) positive moves + positive Markov moves
    with rank <= 5 reach a rank-3 word, and every rank-3 word reached lies in the class of V X Y."""
import sys, itertools
from collections import deque

def artin_nbrs(w, rot):
    n = len(w); out = set()
    if rot and n:
        out.add(w[1:] + w[:1]); out.add(w[-1:] + w[:-1])
    for i in range(n - 1):
        a, b = w[i], w[i + 1]
        if abs(a - b) >= 2: out.add(w[:i] + (b, a) + w[i + 2:])
    for i in range(n - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if a == c and abs(a - b) == 1: out.add(w[:i] + (b, a, b) + w[i + 3:])
    return out

def closure(w, rot):
    seen = {w}; dq = deque([w])
    while dq:
        x = dq.popleft()
        for y in artin_nbrs(x, rot):
            if y not in seen: seen.add(y); dq.append(y)
    return seen

W = lambda s: tuple(int(c) for c in s)
# (a)
cl = closure(W('121212'), False)
listed = {W(s) for s in '112112 121121 121212 122122 211211 212121 212212 221221'.split()}
print('(a) Artin class of 121212 == stated 8 words:', cl == listed, len(cl))
# (b)
exc = set(); 
for w in sorted(cl):
    for c in range(7):
        X, Y = w[:c], w[c:]
        okY = any(y[:2] == (1, 2) for y in closure(Y, False)) if len(Y) >= 2 else False
        okX = any(x[-2:] == (2, 1) for x in closure(X, False)) if len(X) >= 2 else False
        if not (okY or okX): exc.add((''.join(map(str, w)), c))
print('(b) exceptional cuts:', sorted(exc), ' stated: [(112112,2),(112112,3),(211211,3),(211211,4)]')
# (c)
segs = [('23422132', '32321432'), ('3212322', '1231212'), ('21322432', '23412232'), ('2323123', '1213212')]
for a, b in segs:
    print(f'(c) {a} ≡ {b} (Artin, no rotation):', W(b) in closure(W(a), False))
# (d)
def theorem_instance(V, X, Y, MAXR=5):
    sh = lambda u: tuple(x + 1 for x in u)
    start = (sh(V) + sh(X) + (1,) + sh(Y), 4)
    target = closure(V + X + Y, True)
    seen = {start}; dq = deque([start]); reached = False; bad = False
    while dq:
        w, r = dq.popleft()
        if r == 3:
            reached = True
            if w not in target: bad = True
            continue                       # do not explore below rank 3
        nb = {(u, r) for u in artin_nbrs(w, True)}
        if w.count(r - 1) == 1:
            i = w.index(r - 1); nb.add((w[:i] + w[i + 1:], r - 1))
        if r + 1 <= MAXR:
            for i in range(len(w) + 1): nb.add((w[:i] + (r,) + w[i:], r + 1))
        for s in nb:
            if s not in seen:
                seen.add(s); dq.append(s)
        if len(seen) > 3_000_000: return None, None, len(seen)
    return reached, bad, len(seen)

Vs = [(), (1,), (2,), (1, 2), (2, 1), (2, 2)]
allok = True; worst = 0
for V in Vs:
    for w in sorted(cl):
        for c in range(7):
            reached, bad, size = theorem_instance(V, w[:c], w[c:])
            worst = max(worst, size)
            if not reached or bad:
                allok = False; print('   FAIL', V, w, c, reached, bad, size, flush=True)
    print(f'(d) V={V}: all 56 cuts reach rank 3 within rank <= 5 and land in the class of V·X·Y: {allok}  (max states {worst})', flush=True)
