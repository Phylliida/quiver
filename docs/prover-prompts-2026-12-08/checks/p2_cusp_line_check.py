"""Coordinator check (NOT a proof) of astraprover's minimal-index counterexample ((3,4) cusp + transverse line)."""
import itertools
from collections import deque
import numpy as np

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
def perm_word(t):
    L = list(t); w = []; ch = True
    while ch:
        ch = False
        for p in range(len(L) - 1):
            if L[p] > L[p + 1]: L[p], L[p + 1] = L[p + 1], L[p]; w.append(p + 1); ch = True
    return tuple(w)
W = lambda s: tuple(int(c) for c in s)
beta = lambda L, Wd, R: W(L + Wd + R + Wd[::-1])

w = beta('2', '133212', '3')
print('scan word 2·133212·3·212331 =', ''.join(map(str, w)), ' (stated 21332123212331):', w == W('21332123212331'))
# components and mu from the braid
pos = list(range(4))
for g in w: pos[g - 1], pos[g] = pos[g], pos[g - 1]
perm = {pos[i]: i for i in range(4)}
seen = set(); comps = 0
for i in range(4):
    if i not in seen:
        comps += 1; j = i
        while j not in seen: seen.add(j); j = perm[j]
print('closure components:', comps, '(expected 2);  mu = len - n + 1 =', len(w) - 4 + 1, '(expected 11)')
# crossing counts per cut
def counts(word):
    p = list(range(4)); c = {}
    for g in word:
        a, b = p[g - 1], p[g]; k = tuple(sorted((a, b))); c[k] = c.get(k, 0) + 1; p[g - 1], p[g] = b, a
    return c
D4 = closure(perm_word([3, 2, 1, 0]), False); D4sq = closure(perm_word([3, 2, 1, 0]) * 2, False)
print('cut | pairs (1-based) crossing once | divisible by Δ4² | left-divisible by Δ4')
for c in range(14):
    r = w[c:] + w[:c]; cnt = counts(r)
    once = [f'{a+1}{b+1}' for (a, b) in itertools.combinations(range(4), 2) if cnt.get((a, b), 0) < 2]
    cl = closure(r, False)
    d2 = any(x[:12] in D4sq for x in cl); d1 = any(x[:6] in D4 for x in cl)
    print(f'{c+1:3} | {",".join(once):12} | {d2} | {d1}')
# the two stated factorizations
for lhs, rhs in [('32123312133212', '32123' '32123' '3212'), ('21233121332123', '2123' '32123' '32123')]:
    print(f'{lhs} ≡ {rhs}:', W(rhs) in closure(W(lhs), False))
# presentation chain: braid classes (rotation + Artin) agree; last step = reflection (reverse word)
chain = [('2','132132','3'), ('2','312132','3'), ('2','312312','3'), ('3','212312','3'), ('3','212313','2'), ('3','212331','2'), ('2','133212','3')]
cls = [closure(beta(*p), True) for p in chain]
same = [beta(*chain[i + 1]) in cls[i] for i in range(5)]
last = beta(*chain[6])[::-1] in cls[5] or beta(*chain[6]) in cls[5]
print('chain braid classes equal at steps 1-5:', same, '; step 6 (reflection) up to reversal:', last)
# morsification (scaled): F = (X+1+tY) G, G = -Y^3+3Y-X^4+4X^2-2
t = 0.03
def F(X, Y): return (X + 1 + t * Y) * (-Y**3 + 3 * Y - X**4 + 4 * X**2 - 2)
def grad(X, Y):
    G = -Y**3 + 3 * Y - X**4 + 4 * X**2 - 2
    return np.array([G + (X + 1 + t * Y) * (-4 * X**3 + 8 * X), t * G + (X + 1 + t * Y) * (-3 * Y**2 + 3)])
def hess(X, Y, h=1e-6):
    gx = (grad(X + h, Y) - grad(X - h, Y)) / (2 * h); gy = (grad(X, Y + h) - grad(X, Y - h)) / (2 * h)
    return np.array([gx, gy]).T
pts = []
for X0 in np.linspace(-2.5, 2.5, 60):
    for Y0 in np.linspace(-2.5, 2.5, 60):
        z = np.array([X0, Y0])
        for _ in range(60):
            Hm = hess(*z)
            try: z = z - np.linalg.solve(Hm, grad(*z))
            except np.linalg.LinAlgError: break
            if np.linalg.norm(z) > 10: break
        if np.linalg.norm(grad(*z)) < 1e-9 and np.linalg.norm(z) < 10 and not any(np.linalg.norm(z - p) < 1e-5 for p in pts):
            pts.append(z)
sad = [p for p in pts if np.linalg.det(hess(*p)) < 0]
ext = [p for p in pts if np.linalg.det(hess(*p)) > 0]
print(f'morsification t={t}: {len(pts)} real critical points ({len(sad)} saddles, {len(ext)} extrema); '
      f'max |F| at saddles = {max(abs(F(*p)) for p in sad):.2e}')
