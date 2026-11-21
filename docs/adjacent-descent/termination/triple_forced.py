"""Forced (greedy) dynamics of the isolated rank-1 triple: at each step take the admissible move with the
LARGEST decrease (greedy), or the smallest (minstep). Report lengths at several precisions."""
import sys, random
from mpmath import mp, mpf, sqrt, nstr
sys.path.insert(0, '.')
from triple_model import succ
def run(P, pol, N):
    for k in range(N):
        S = succ(P)
        if not S: return k, P
        dec = lambda Q: sum(abs(x) for x in P) - sum(abs(x) for x in Q)
        P = max(S, key=dec) if pol == 'greedy' else min(S, key=dec)
    return N, P
def main():
  pass
if __name__ == "__main__":
 rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); tally = {}
 for t in range(N):
    coef = [(rng.randint(-30, 30), rng.randint(-30, 30), rng.randint(-30, 30)) for i in range(3)]
    for pol in ('greedy', 'minstep'):
        out = []
        for dps in (30, 60):
            mp.dps = dps
            P = tuple(a + b * sqrt(2) + c * sqrt(3) for a, b, c in coef)
            out.append(run(P, pol, 20000)[0])
        sg = ''.join('+' if a + b * 1.4142 + c * 1.732 > 0 else '-' for a, b, c in coef)
        key = (pol, 'same' if out[0] == out[1] else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        if out[0] != out[1] and pol == 'greedy': print('GREEDY-DIFF', sg, coef, out, flush=True)
 print(tally)
