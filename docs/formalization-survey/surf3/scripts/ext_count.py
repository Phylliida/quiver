import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts')
from quivers import *
from exceptional import Q
# allowed connected 3-vertex quivers: those in finite classes (weights <= 2 throughout)
allowed = set()
for w in itertools.product(range(-2, 3), repeat=3):
    M = ((0, w[0], -w[2]), (-w[0], 0, w[1]), (w[2], -w[1], 0))
    if sum(1 for x in w if x != 0) < 2: continue
    L = mutclass(M, limit=1000, bound=2)
    if L is not None:
        allowed.add(canon(M)[0])
print('allowed 3-vertex canonical forms:', len(allowed))
def survivors(R):
    m = len(R); res = []
    def rec(ws):
        k = len(ws)
        if k == m:
            if any(ws): res.append(tuple(ws))
            return
        for x in range(-2, 3):
            ws2 = ws + [x]; ok = True
            for a in range(k):
                # triple (u, a, k)
                wa, wb, ab = ws2[a], x, R[a][k]
                if sum(1 for t in (wa, wb, ab) if t != 0) >= 2:
                    M = ((0, wa, wb), (-wa, 0, ab), (-wb, -ab, 0))
                    if canon(M)[0] not in allowed: ok = False; break
            if ok: rec(ws2)
    rec([])
    return res
for name in sys.argv[1:]:
    print(name, len(survivors(Q[name])), flush=True)
