"""Coordinator check (NOT a proof) of astraprover's D_{2r+3} claims: BFS over positive words at fixed rank under
cyclic rotation, far commutation and braid relations (xyx <-> yxy)."""
import sys
from collections import deque

def neighbours(w):
    n = len(w)
    out = set()
    out.add(w[1:] + w[:1]); out.add(w[-1:] + w[:-1])          # rotations
    for i in range(n - 1):
        a, b = w[i], w[i + 1]
        if abs(a - b) >= 2: out.add(w[:i] + (b, a) + w[i + 2:])
    for i in range(n - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if a == c and abs(a - b) == 1: out.add(w[:i] + (b, a, b) + w[i + 3:])
    return out

def closure(w, cap=2_000_000):
    seen = {w}; dq = deque([w])
    while dq:
        x = dq.popleft()
        for y in neighbours(x):
            if y not in seen:
                seen.add(y); dq.append(y)
                if len(seen) > cap: raise RuntimeError('too big')
    return seen

def W(s): return tuple(int(c) for c in s)

for r in [1, 2, 3]:
    h = 2 * r - 1
    w = W('1' + '22' + '3' * (2 * r) + '22' + '3')
    cl = closure(w)
    threes = {x.count(3) for x in cl}
    print(f'r={r}: rank-4 class of w has {len(cl)} words; #3 values {threes} (claim: {{{2*r+1}}})', flush=True)
    a = W('1' + '22' + '3' + '4' + '3' * h + '22' + '3')            # after inserting 4
    b = W('1' + '2' + '3' + '2' + '3' + '2' + '3' * h + '4' + '3')   # claimed, unique 4
    cla = closure(a)
    print(f'   rank5: (1 2^2 3 4 3^h 2^2 3) ~ (1 2 3 2 3 2 3^h 4 3): {b in cla}; class size {len(cla)}', flush=True)
    c = W('123232' + '3' * (h + 1))                                   # after deleting 4
    d = W('1' + '2' * (h + 2) + '1' + '232')                          # 1 2^{h+2} 1 (232) with unique 3
    print(f'   rank4: (1 2 3 2 3 2 3^(h+1)) ~ (1 2^(h+2) 1 2 3 2): {d in closure(c)}', flush=True)
    e = W('1' + '2' * (h + 2) + '1' + '22')                           # after deleting 3
    f = W('121212' + '2' * h)
    g = W('11' + '2' + '11' + '2' * (2 * r))                          # rank-3 scan word (cycled)
    ce = closure(e)
    print(f'   rank3: (1 2^(h+2) 1 2^2) ~ (12)^3 2^h: {f in ce};  rank-3 scan 1^2 2 1^2 2^(2r) ~ (12)^3 2^h: {f in closure(g)}', flush=True)
