"""Coordinator check (NOT a proof) of astraprover's all-rank bottom-fold theorem for words divisible by Δ_n².
(A) Fact 1: H_{s,m+s} reduces by s top deletions + Artin relations (no rotation) to H_{s,m}·(Δ_s² on positions m+1..m+s).
(B) Block factorization: Δ_n² ≡ Δ_m²·H_{m,s}·H_{s,m}·(Δ_s² on top) (Artin, no rotation), n ≤ 4.
(C) Theorem instances, n = 3: every positive word of length 7 divisible by Δ₃² (incl. twists exposed only by Artin
    moves across the cut), every cut: fold reaches rank 3 inside the class of the word, top-only moves, rank ≤ 5."""
import random
from collections import deque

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

def perm_word(target):
    L = list(target); w = []
    changed = True
    while changed:
        changed = False
        for p in range(len(L) - 1):
            if L[p] > L[p + 1]: L[p], L[p + 1] = L[p + 1], L[p]; w.append(p + 1); changed = True
    return tuple(w)

def H(u, v):   # lower u block (positions 1..u) -> top, upper v block -> bottom, internal order kept
    return perm_word([v + p for p in range(u)] + [p for p in range(v)])

def Delta(n): return perm_word(list(range(n - 1, -1, -1)))
sh = lambda w, k: tuple(x + k for x in w)

# (A)
def reduces(start, rank, final_rank, target_class):
    seen = {(start, rank)}; dq = deque([(start, rank)])
    while dq:
        w, r = dq.popleft()
        if r == final_rank:
            if w in target_class: return True
            continue
        nb = {(u, r) for u in nbrs(w, False)}
        if w.count(r - 1) == 1:
            i = w.index(r - 1); nb.add((w[:i] + w[i + 1:], r - 1))
        for x in nb:
            if x not in seen: seen.add(x); dq.append(x)
    return False

for m, s in [(1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (1, 3), (3, 2), (2, 3)]:
    N = m + s
    tgt = closure(H(s, m) + sh(Delta(s) * 2, m), False)
    print(f'(A) m={m} s={s}: H_(s,N) -> H_(s,m)·Δ_s² by {s} top deletions:', reduces(H(s, N), N + s, m + s, tgt), flush=True)
# (B)
for n in [2, 3, 4]:
    cl = closure(Delta(n) * 2, False)
    for m in range(1, n):
        s = n - m
        rhs = Delta(m) * 2 + H(m, s) + H(s, m) + sh(Delta(s) * 2, m)
        print(f'(B) n={n} m={m}: Δ_n² ≡ Δ_m²·H_(m,s)·H_(s,m)·Δ_s²(top):', rhs in cl, f'(class size {len(cl)})', flush=True)
# (C)
D2 = closure(Delta(3) * 2, False)
def divisible(w):
    return any(x[:6] in D2 for x in closure(w, False))
def instance(U, c, MAXR=5):
    start = (sh(U[:c], 1) + (1,) + sh(U[c:], 1), 4)
    target = closure(U, True)
    seen = {start}; dq = deque([start]); reached = bad = False
    while dq:
        w, r = dq.popleft()
        if r == 3:
            reached = True; bad |= w not in target; continue
        nb = {(u, r) for u in nbrs(w, True)}
        if w.count(r - 1) == 1:
            i = w.index(r - 1); nb.add((w[:i] + w[i + 1:], r - 1))
        if r + 1 <= MAXR:
            for i in range(len(w) + 1): nb.add((w[:i] + (r,) + w[i:], r + 1))
        for x in nb:
            if x not in seen: seen.add(x); dq.append(x)
    return reached and not bad
import itertools
words7 = [w for w in itertools.product((1, 2), repeat=7) if divisible(w)]
fails = [(w, c) for w in words7 for c in range(8) if not instance(w, c)]
written = lambda w, c: any(w[a:a + 6] in D2 for a in range(len(w) - 5) if a >= c or a + 6 <= c)
nonwritten = sum(1 for w in words7 for c in range(8) if not written(w, c))
print(f'(C) n=3, length 7: {len(words7)} divisible words x 8 cuts = {8*len(words7)} instances '
      f'({nonwritten} with no written Δ² block avoiding the cut); failures: {fails}', flush=True)
