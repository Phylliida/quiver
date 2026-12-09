"""Coordinator check (NOT a proof): (1) cap-slide identity instance; (2) outer A3 substitution with context;
(3) chain-theorem instance: single bottom folds of the E6+line scan 21332123212331 at all 15 cuts are undone with
top-only positive moves (BFS, rank <= MAXR, state cap)."""
import sys
from collections import deque
MAXR = int(sys.argv[1]) if len(sys.argv) > 1 else 5
def nbrs(w, rot):
    n = len(w); out = set()
    if rot and n: out.add(w[1:] + w[:1]); out.add(w[-1:] + w[:-1])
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
        for y in nbrs(dq.popleft(), rot):
            if y not in seen: seen.add(y); dq.append(y)
    return seen
W = lambda s: tuple(int(c) for c in s)
# (1) j i R0 j ≡ i j R0 i with |i-j|=1 and R0 commuting with i, j: e.g. j=2,i=3, R0=(5,) on 6 strands
print('(1) 2 3 5 2 ≡ 3 2 5 3:', W('3253') in closure(W('2352'), False))
# (2) outer A3 substitution: context V on strands 1..3 (gens 1,2), block a^4 with a=3 -> acbacb (a=3,b=4,c=5), rank 6 -> 4
def reach(start, rank, target, final, MAXR, cap=2_000_000):
    seen = {(start, rank)}; dq = deque([(start, rank)])
    while dq:
        w, r = dq.popleft()
        if r == final:
            if w in target: return True, len(seen)
            continue
        nb = {(u, r) for u in nbrs(w, True)}
        if w.count(r - 1) == 1:
            i = w.index(r - 1); nb.add((w[:i] + w[i + 1:], r - 1))
        if r + 1 <= MAXR:
            for i in range(len(w) + 1): nb.add((w[:i] + (r,) + w[i:], r + 1))
        for x in nb:
            if x not in seen:
                seen.add(x); dq.append(x)
                if len(seen) > cap: return None, len(seen)
    return False, len(seen)
V = W('1213')
r2 = reach(V[:2] + W('354354') + V[2:], 6, closure(V[:2] + W('3333') + V[2:], True), 4, 6)
print('(2) outer A3 substitution with context (V=1213, a=3): reduced to rank 4 in target class:', r2)
# (3)
w = W('21332123212331'); tgt = closure(w, True)
print('(3) rank-4 class of the E6+line scan (with rotations):', len(tgt), flush=True)
res = []
CUTS = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else range(len(w) + 1)
CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000
for c in CUTS:
    start = tuple(x + 1 for x in w[:c]) + (1,) + tuple(x + 1 for x in w[c:])
    ok, size = reach(start, 5, tgt, 4, MAXR, CAP)
    res.append(ok); print(f'   cut {c}: {ok} ({size} states)', flush=True)
print(f'(3) MAXR={MAXR}: all cuts undone: {all(r is True for r in res)}')
