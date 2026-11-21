"""Isolated rank-1 triple in the adjacent setting: points P1,P2,P3 (sequence order) on a line; a move at
adjacent positions (i,i+1) with P_i, P_{i+1} of the same sign replaces the point farther from 0 by its
reflection through the nearer one, the new point taking the mirrored sequence position. Explore ALL
move choices (DFS) and report the longest run. Values a+b*sqrt2+c*sqrt3 handled with mpmath (dps 50)."""
import sys, random
from mpmath import mp, mpf, sqrt
mp.dps = 50
def succ(P):
    out = []
    for i in (0, 1):
        a, b = P[i], P[i + 1]
        if (a > 0) != (b > 0): continue
        Q = list(P)
        if abs(a) < abs(b): Q[i], Q[i + 1] = 2 * a - b, a       # sigma: far at i+1
        else: Q[i], Q[i + 1] = b, 2 * b - a                     # sigma^{-1}: far at i
        out.append(tuple(Q))
    return out
def longest(P, depth, cap):
    best = 0; stack = [(P, 0)]; nodes = 0
    while stack:
        Q, d = stack.pop(); nodes += 1
        if nodes > cap: return best, 'cap'
        best = max(best, d)
        if d >= depth: return best, 'deep'
        for R in succ(Q): stack.append((R, d + 1))
    return best, 'done'
def main():
  rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); worst = 0
  for t in range(N):
    P = []
    for i in range(3):
        a, b, c = rng.randint(-30, 30), rng.randint(-30, 30), rng.randint(-30, 30)
        P.append(a + b * sqrt(2) + c * sqrt(3))
    res = longest(tuple(P), 400, 200000)
    worst = max(worst, res[0])
    if res[1] != 'done' or res[0] > 60: print('LONG', [mp.nstr(x, 8) for x in P], res, flush=True)
  print('max longest run', worst)
if __name__ == '__main__': main()
