#!/usr/bin/env python3
"""Window certificates for C'(1/6) over C2*C2*C2*K (numerical experiment, BLUEPRINT-SC.md section 4).

Relators r_g = h_g * g^-1, h_g a reduced word of even length n in the involutions t0, t1, t2 (no two equal
consecutive letters), one K-syllable g^-1 per relator; W relators. Cyclic strings of length n+1 (relators and
inverses: the inverse of h g^-1 is g h^rev). Windows of length L that contain the K-symbol are automatically
distinct (distinct symbol, or same symbol at a different offset), so the certificate is: the 2W(n-L+1) "pure"
windows (length-L factors of h_g and of reversed h_g) are pairwise distinct.  Then every piece has length
<= L+1 (BLUEPRINT-SC.md, Lemma W), and C'(1/6) holds as soon as 6(L+1) < n+1.

Run: python3 -I docs/small-cancellation/window_experiment.py   (seed fixed; ~10 s)
"""
import random
import sys


def rand_word(n, rng):
    w = [rng.randrange(3)]
    while len(w) < n:
        w.append((w[-1] + 1 + rng.randrange(2)) % 3)
    return w


def pure_windows(words, L):
    out = []
    for h in words:
        for s in (h, h[::-1]):
            for p in range(len(s) - L + 1):
                out.append(tuple(s[p:p + L]))
    return out


def ok(words, L):
    ws = pure_windows(words, L)
    return len(ws) == len(set(ws))


def ok_wild(words, L):
    """All length-L cyclic windows of the 2W strings h_g* and *h_g^rev distinct, with every K-syllable
    (and its inverse) written as the same symbol '*' (no assumption on the elements g of K)."""
    ws = []
    for h in words:
        for s in (h + ['*'], ['*'] + h[::-1]):
            m = len(s)
            for p in range(m):
                ws.append(tuple(s[(p + k) % m] for k in range(L)))
    return len(ws) == len(set(ws))


def max_piece_full(words):
    """Longest common factor between two distinct positions of the cyclic strings (K-symbols as letters):
    the largest length of a piece made of full syllables."""
    strings = []
    for g, h in enumerate(words):
        strings.append(h + [('K', g)])
        strings.append([('Ki', g)] + h[::-1])
    best = 0
    starts = [(i, p) for i, s in enumerate(strings) for p in range(len(s))]
    def ext(a, b):
        (i, p), (j, q) = a, b
        si, sj = strings[i], strings[j]
        k = 0
        while k < len(si) and si[(p + k) % len(si)] == sj[(q + k) % len(sj)]:
            k += 1
        return k
    for x in range(len(starts)):
        for y in range(x + 1, len(starts)):
            best = max(best, ext(starts[x], starts[y]))
    return best


def greedy(W, n, L, rng, tries=200):
    """Build W words letter by letter, avoiding windows already used (forward and reversed)."""
    for _ in range(tries):
        used = set()
        words = []
        fail = False
        for _g in range(W):
            for _attempt in range(50):
                h = [rng.randrange(3)]
                local = set()
                good = True
                while len(h) < n:
                    cands = [(h[-1] + 1) % 3, (h[-1] + 2) % 3]
                    rng.shuffle(cands)
                    placed = False
                    for c in cands:
                        if len(h) + 1 >= L:
                            win = tuple(h[len(h) + 1 - L:] + [c])
                            if win in used or win in local or win[::-1] in used or win[::-1] in local \
                                    or win == win[::-1]:
                                continue
                        h.append(c)
                        if len(h) >= L:
                            win = tuple(h[-L:])
                            local.add(win)
                            local.add(win[::-1])
                        placed = True
                        break
                    if not placed:
                        good = False
                        break
                if good:
                    used |= local
                    words.append(h)
                    break
            else:
                fail = True
                break
        if not fail and ok(words, L) and ok_wild(words, L):
            return words
    return None


def main():
    rng = random.Random(20261130)
    W, n, L = 6, 108, 17
    trials = 400
    sets = [[rand_word(n, rng) for _ in range(W)] for _ in range(trials)]
    succ = sum(ok(c, L) for c in sets)
    succw = sum(ok(c, L) and ok_wild(c, L) for c in sets)
    nwin = 2 * W * (n - L + 1)
    space = 3 * 2 ** (L - 1)
    print(f'random words, W={W}, n={n}, L={L}: {succ}/{trials} pass '
          f'({nwin} pure windows in a space of {space}; birthday estimate exp(-{nwin**2/(2*space):.2f})); '
          f'{succw}/{trials} also pass the wildcard check')
    words = None
    for _ in range(2000):
        cand = [rand_word(n, rng) for _ in range(W)]
        if ok(cand, L):
            words = cand
            break
    if words:
        mp = max_piece_full(words)
        print(f'  a passing random set: longest full-syllable common factor = {mp} (< L = {L}); '
              f'pieces <= {L + 1}; 6*{L + 1} = {6 * (L + 1)} < {n + 1}: {6 * (L + 1) < n + 1}')
    print('greedy search for the shortest relators (n = 6L + 6, so 6(L+1) < n+1):')
    for W in (6, 4):
        for L in range(17, 6, -1):
            n = 6 * L + 6
            words = greedy(W, n, L, rng)
            if words is None:
                print(f'  W={W}: L={L} (n={n}) not found')
                break
            print(f'  W={W}: L={L}, h-length n={n}, relator length {n + 1}: certificate (pure + wildcard) found '
                  f'({2 * W * (n - L + 1)} pure windows / {3 * 2 ** (L - 1)})')
    sys.stdout.flush()


if __name__ == '__main__':
    main()
