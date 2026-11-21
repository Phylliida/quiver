import sys
sys.path.insert(0, '.')
from triple_model import succ
from mpmath import mp, mpf, sqrt, nstr
mp.dps = int(sys.argv[1])
P = (40 + 0 * sqrt(2), 42 + sqrt(2) / 2, 34 + sqrt(3) / 2)   # all positive, generic
# depth-first with preference: try to keep going as long as possible (prefer move whose result keeps all signs equal)
def run(P, policy, N):
    seq = [P]
    for k in range(N):
        S = succ(P)
        if not S: return seq, 'end'
        if policy == 'first': P = S[0]
        elif policy == 'last': P = S[-1]
        elif policy == 'greedy': P = max(S, key=lambda Q: sum(abs(x) for x in P) - sum(abs(x) for x in Q))
        elif policy == 'minstep': P = min(S, key=lambda Q: sum(abs(x) for x in P) - sum(abs(x) for x in Q))
        seq.append(P)
    return seq, 'cap'
for pol in ('first', 'last', 'greedy', 'minstep'):
    seq, why = run(P, pol, 100000)
    print(pol, why, len(seq) - 1, [nstr(x, 6) for x in seq[-1]])
seq, why = run(P, 'minstep', 40)
for Q in seq: print([nstr(x, 10) for x in Q])
