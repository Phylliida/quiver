"""Coordinator check (NOT a proof): from 12233 (rank 4), positive moves (rotations, far commutations, braid relations)
plus positive Markov moves (insert/delete a unique top generator) with ranks <= MAXR never reach a rank-3 word."""
import sys
from collections import deque
MAXR = int(sys.argv[1]) if len(sys.argv) > 1 else 5

def neighbours(state):
    w, r = state  # r = strand count; letters 1..r-1
    n = len(w); out = set()
    if n:
        out.add((w[1:] + w[:1], r)); out.add((w[-1:] + w[:-1], r))
    for i in range(n - 1):
        a, b = w[i], w[i + 1]
        if abs(a - b) >= 2: out.add((w[:i] + (b, a) + w[i + 2:], r))
    for i in range(n - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if a == c and abs(a - b) == 1: out.add((w[:i] + (b, a, b) + w[i + 3:], r))
    top = r - 1
    if w.count(top) == 1:                       # delete unique top generator (rank r -> r-1)
        i = w.index(top); out.add((w[:i] + w[i + 1:], r - 1))
    if r + 1 <= MAXR:                           # insert top generator sigma_r anywhere (rank r -> r+1)
        for i in range(n + 1): out.add((w[:i] + (r,) + w[i:], r + 1))
    return out

start = ((1, 2, 2, 3, 3), 4)
seen = {start}; dq = deque([start]); reached3 = False
while dq:
    s = dq.popleft()
    if s[1] <= 3: reached3 = True; break
    for t in neighbours(s):
        if t not in seen:
            seen.add(t); dq.append(t)
print(f'MAXR={MAXR}: explored {len(seen)} states; reached rank 3: {reached3}')
