"""Coordinator check (NOT a proof): every positive 3-strand word in the positive cyclic class of some Δ₃²·V has a literal
cyclic cut with Δ₃² as a left divisor (Artin, no rotation). Exhaustive for word lengths 6..L."""
import sys, itertools
from collections import deque
L = int(sys.argv[1])
def nbrs(w, rot):
    n = len(w); out = set()
    if rot and n: out.add(w[1:] + w[:1]); out.add(w[-1:] + w[:-1])
    for i in range(n - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if a == c and a != b: out.add(w[:i] + (b, a, b) + w[i + 3:])
    return out
def closure(w, rot):
    seen = {w}; dq = deque([w])
    while dq:
        for y in nbrs(dq.popleft(), rot):
            if y not in seen: seen.add(y); dq.append(y)
    return seen
D2 = closure((1, 2, 1, 2, 1, 2), False)
memo = {}
def left_div(w):
    if w not in memo: memo[w] = any(x[:6] in D2 for x in closure(w, False))
    return memo[w]
for n in range(6, L + 1):
    done = set(); classes = 0; bad = []
    for w in itertools.product((1, 2), repeat=n):
        if w in done: continue
        cl = closure(w, True); done |= cl
        if not any(left_div(x) for x in cl if x[:1] in ((1,), (2,))): continue
        classes += 1
        for x in cl:
            if not any(left_div(x[c:] + x[:c]) for c in range(n)): bad.append(x); break
    print(f'length {n}: {classes} cyclic classes containing a Δ₃²-divisible word; words with no literal Δ₃² cut: {bad[:5]}', flush=True)
