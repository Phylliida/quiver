#!/usr/bin/env python3
"""Search for S3-closed window certificates (MISC3, CEPFREE-ASSESSMENT.md, section on the 35-vertex route).

Family: W base words h_0..h_{W-1}, reduced over {0,1,2} (consecutive letters distinct), length n.
Closure: all 6 letter permutations pi in S3 applied to each base word (6W words).
Condition (Lean `WinHyp` of SmallCancel/FreeProd/Corners.lean, applied to the closed family):
  the cyclic windows of length L of strW(h, eps) (eps = true: h ++ [None]; eps = false: None :: reverse h),
  at positions 0..n, are pairwise distinct over all (word, eps, position); and 6(L+1) < n+1.
Equivalently: base windows pairwise distinct modulo S3, each with trivial S3-stabiliser.
Usage: s3_window_search.py W n L [seed] [iters]
"""
import itertools
import random
import sys

PERMS = list(itertools.permutations(range(3)))


def strw(h, eps):
    return [x for x in h] + [None] if eps else [None] + list(reversed(h))


def windows(h, n, L):
    out = []
    for eps in (True, False):
        s = strw(h, eps)
        for p in range(n + 1):
            out.append(tuple(s[(p + i) % (n + 1)] for i in range(L)))
    return out


def canon(w):
    best = None
    for pi in PERMS:
        img = tuple(None if x is None else pi[x] for x in w)
        if best is None or img < best:
            best = img
    return best


def stab_trivial(w):
    letters = {x for x in w if x is not None}
    return len(letters) >= 2


def cost(words, n, L):
    seen = {}
    bad = 0
    for h in words:
        for w in windows(h, n, L):
            if not stab_trivial(w):
                bad += 1
            c = canon(w)
            seen[c] = seen.get(c, 0) + 1
    bad += sum(v - 1 for v in seen.values() if v > 1)
    return bad


def rand_word(n, rng):
    h = [rng.randrange(3)]
    while len(h) < n:
        h.append(rng.choice([x for x in range(3) if x != h[-1]]))
    return h


def mutate(words, n, rng):
    ws = [list(h) for h in words]
    j = rng.randrange(len(ws))
    i = rng.randrange(n)
    h = ws[j]
    forb = set()
    if i > 0:
        forb.add(h[i - 1])
    if i < n - 1:
        forb.add(h[i + 1])
    opts = [x for x in range(3) if x not in forb and x != h[i]]
    if opts:
        h[i] = rng.choice(opts)
    return ws


def main():
    W, n, L = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    iters = int(sys.argv[5]) if len(sys.argv) > 5 else 200000
    assert 6 * (L + 1) < n + 1, "bound 6(L+1) < n+1 fails"
    rng = random.Random(seed)
    words = [rand_word(n, rng) for _ in range(W)]
    c = cost(words, n, L)
    T = 1.0
    for it in range(iters):
        if c == 0:
            break
        cand = mutate(words, n, rng)
        cc = cost(cand, n, L)
        if cc <= c or rng.random() < pow(2.718, (c - cc) / T):
            words, c = cand, cc
        T = max(0.05, T * 0.9999)
    print("W n L =", W, n, L, "cost", c, "iters", it)
    if c == 0:
        for h in words:
            print("".join(map(str, h)))


if __name__ == "__main__":
    main()
