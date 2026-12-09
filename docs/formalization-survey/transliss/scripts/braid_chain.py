#!/usr/bin/env python3
"""Find a chain of single Artin moves between two positive braid words (BFS), as a list of positions for the Lean
checker `FPSTConj.mvs` (TransLiss/Figures.lean): at position p, `artinMv` swaps far letters w[p], w[p+1], or replaces
w[p..p+2] = i,i+1,i by i+1,i,i+1 (or conversely).  Only used to *find* certificates; Lean re-checks them.
Usage: python3 -I braid_chain.py "1 3 2 ..." "1 3 2 ..."
"""
import sys
from collections import deque


def mv(w, p):
    w = list(w)
    if p + 2 < len(w) and w[p] == w[p + 2] and (w[p + 1] == w[p] + 1 or w[p] == w[p + 1] + 1):
        x, y = w[p], w[p + 1]
        w[p:p + 3] = [y, x, y]
        return tuple(w)
    if p + 1 < len(w) and abs(w[p] - w[p + 1]) >= 2:
        w[p], w[p + 1] = w[p + 1], w[p]
        return tuple(w)
    return tuple(w)


def chain(u, v):
    u, v = tuple(u), tuple(v)
    par = {u: None}
    dq = deque([u])
    while dq:
        w = dq.popleft()
        if w == v:
            out = []
            while par[w] is not None:
                w0, p = par[w]
                out.append(p)
                w = w0
            return out[::-1], len(par)
        for p in range(len(w)):
            x = mv(w, p)
            if x not in par:
                par[x] = (w, p)
                dq.append(x)
    return None, len(par)


if __name__ == '__main__':
    u = [int(t) for t in sys.argv[1].split()]
    v = [int(t) for t in sys.argv[2].split()]
    ps, n = chain(u, v)
    print('explored', n, 'chain', ps)
