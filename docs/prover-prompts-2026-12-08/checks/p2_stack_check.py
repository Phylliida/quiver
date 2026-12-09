"""Coordinator check (NOT a proof): (E) astraprover's 4-strand circular example; (S) stack-theorem instances."""
import sys, random, itertools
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
W = lambda s: tuple(int(c) for c in s)
rots = lambda w: [w[k:] + w[:k] for k in range(len(w))]

# (E1) each chain step is one circular Artin move
chain = '11231231231232 11213231231232 11212321231232 11121321231232 11121321213232 11121321213323 11213212133213 11312132121332'.split()
ok = all(any(r2 in nbrs(r1, False) for r1 in rots(W(a)) for r2 in rots(W(b))) for a, b in zip(chain, chain[1:]))
print('(E1) every chain step is a single circular Artin move:', ok)
# (E2) first word is a cyclic form of Δ4²·21
D2 = closure(W('123121321232'[:0]) or (), False)  # placeholder
def perm_word(target):
    L = list(target); w = []; ch = True
    while ch:
        ch = False
        for p in range(len(L) - 1):
            if L[p] > L[p + 1]: L[p], L[p + 1] = L[p + 1], L[p]; w.append(p + 1); ch = True
    return tuple(w)
D4sq = closure(perm_word([3, 2, 1, 0]) * 2, False)
found = any(any(x[-2:] == (2, 1) and x[:12] in D4sq for x in closure(r, False)) for r in rots(W(chain[0])))
print('(E2) 11231231231232 is (up to rotation + Artin) Δ4²·21:', found)
# (E3) crossing counts at the 14 cuts of the last word
def counts(w, n):
    pos = list(range(n)); cnt = {}
    for g in w:
        a, b = pos[g - 1], pos[g]
        key = tuple(sorted((a, b))); cnt[key] = cnt.get(key, 0) + 1
        pos[g - 1], pos[g] = b, a
    return cnt
last = W(chain[-1]); res = []
for c in range(14):
    cnt = counts(last[c:] + last[:c], 4)
    lows = sorted((k, cnt.get(k, 0)) for k in itertools.combinations(range(4), 2) if cnt.get(k, 0) < 2)
    res.append(lows)
print('(E3) pairs (starting strands 0..3) crossing < 2 times at each cut:')
for c, l in enumerate(res, 1): print('   cut', c, l)
print('   every cut has such a pair (so no Δ4² Artin divisor at any literal cut):', all(res))

# (S) stack theorem instances: core = Δ3² word (rank 3), r = 2 low letters inserted, start rank 5
def reach(start, rank, target, final_rank, MAXR, cap=1_500_000):
    seen = {(start, rank)}; dq = deque([(start, rank)]); reached = bad = False
    while dq:
        w, r = dq.popleft()
        if r == final_rank:
            reached = True; bad |= w not in target; continue
        nb = {(u, r) for u in nbrs(w, True)}
        if w.count(r - 1) == 1:
            i = w.index(r - 1); nb.add((w[:i] + w[i + 1:], r - 1))
        if r + 1 <= MAXR:
            for i in range(len(w) + 1): nb.add((w[:i] + (r,) + w[i:], r + 1))
        for x in nb:
            if x not in seen:
                seen.add(x); dq.append(x)
                if len(seen) > cap: return None, len(seen)
    return reached and not bad, len(seen)
random.seed(3)
cores = sorted(closure(W('121212'), False))
inst = []
for _ in range(25):
    U = random.choice(cores); core = tuple(x + 2 for x in U)
    w = list(core); i1, i2 = sorted(random.sample(range(len(w) + 2), 2))
    w.insert(i1, random.choice([1, 2])); 
    other = 2 if w[i1] == 1 else 1
    w.insert(i2, other)
    inst.append((tuple(w), U))
for MAXR in [5, 6]:
    good = 0; capped = 0; failed = []
    for w, U in inst:
        r, size = reach(w, 5, closure(U, True), 3, MAXR)
        if r is None: capped += 1
        elif r: good += 1
        else: failed.append(w)
    print(f'(S) r=2 stacks on Δ3² cores, MAXR={MAXR}: {good}/{len(inst)} reduce to the core class; capped {capped}; not reached {len(failed)}', flush=True)
