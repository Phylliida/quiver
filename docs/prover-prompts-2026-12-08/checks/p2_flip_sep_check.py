"""Coordinator check (NOT a proof): from 132211223 (rank 4), positive moves + positive top Markov moves with rank <= MAXR
never reach rank 3 nor the class of the flipped five-track scan 4243414342 (rank 5)."""
import sys
from collections import deque
MAXR = int(sys.argv[1])
def nbrs(state):
    w, r = state; n = len(w); out = set()
    if n: out.add((w[1:] + w[:1], r)); out.add((w[-1:] + w[:-1], r))
    for i in range(n - 1):
        a, b = w[i], w[i + 1]
        if abs(a - b) >= 2: out.add((w[:i] + (b, a) + w[i + 2:], r))
    for i in range(n - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if a == c and abs(a - b) == 1: out.add((w[:i] + (b, a, b) + w[i + 3:], r))
    if w.count(r - 1) == 1:
        i = w.index(r - 1); out.add((w[:i] + w[i + 1:], r - 1))
    if r + 1 <= MAXR:
        for i in range(n + 1): out.add((w[:i] + (r,) + w[i:], r + 1))
    return out
W = lambda s: tuple(int(c) for c in s)
start = (W('132211223'), 4); target = W('4243414342')
seen = {start}; dq = deque([start]); r3 = hit = False
while dq:
    s = dq.popleft()
    if s[1] <= 3: r3 = True
    if s[1] == 5 and s[0] == target: hit = True
    for t in nbrs(s):
        if t not in seen: seen.add(t); dq.append(t)
print(f'MAXR={MAXR}: {len(seen)} states; rank 3 reached: {r3}; flipped scan 4243414342 reached: {hit}')
# sanity: the stated scan words
print('original (1,3221,∅) =', ''.join(map(str, W('1') + W('3221') + W('3221')[::-1])), '; flipped (4,2434,1) =',
      ''.join(map(str, W('4') + W('2434') + W('1') + W('2434')[::-1])))
