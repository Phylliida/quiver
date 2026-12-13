"""Coordinator's independent replay of the P6(vi) instance (textbook mutation formula, int64 with
per-step overflow guard). Usage: python3 -I p6_replay.py <dir with B_C.txt.gz B_star.txt.gz word.txt permutation.txt>"""
import sys, gzip
from math import gcd
from functools import reduce
import numpy as np

d = sys.argv[1]
def load(name):
    return np.loadtxt(f"{d}/{name}", dtype=np.int64)
B = load("B_C.txt.gz"); S = load("B_star.txt.gz")
word = np.loadtxt(f"{d}/word.txt", dtype=np.int64).ravel()
perm = np.loadtxt(f"{d}/permutation.txt", dtype=np.int64).ravel()
N = B.shape[0]
assert B.shape == S.shape == (N, N) and (B == -B.T).all() and (S == -S.T).all()
print("N", N, "word", len(word), "perm ok", sorted(perm.tolist()) == list(range(N)))
print("all even B(C):", bool((B % 2 == 0).all()), " B*:", bool((S % 2 == 0).all()))
def comps(M):
    adj = M != 0; seen = np.zeros(N, bool); c = 0
    for s in range(N):
        if seen[s]: continue
        c += 1; st = [s]; seen[s] = True
        while st:
            u = st.pop()
            for v in np.flatnonzero(adj[u] & ~seen): seen[v] = True; st.append(v)
    return c
print("components B(C):", comps(B), " B*:", comps(S))
peak = int(np.abs(B).max())
for k in word:
    c = B[:, k].copy()                      # c_i = b_ik
    r = B[k, :].copy()                      # r_j = b_kj
    m = int(np.abs(c).max()); assert m * m + int(np.abs(B).max()) < 2**62, "overflow risk"
    corr = np.outer(np.maximum(c, 0), np.maximum(r, 0)) - np.outer(np.maximum(-c, 0), np.maximum(-r, 0))
    B = B + corr
    B[k, :] = -r; B[:, k] = -c
    peak = max(peak, int(np.abs(B).max()))
assert (B == -B.T).all()
ok = (B == S[np.ix_(perm, perm)]).all()
print("endpoint mu_word(B(C)) == relabel(perm, B*):", bool(ok), " peak_abs:", peak)
rg = lambda M: [reduce(gcd, map(int, np.abs(row))) for row in M]
print("row-gcd multiset equal (B(C) vs B*):", sorted(rg(load('B_C.txt.gz'))) == sorted(rg(S)))
