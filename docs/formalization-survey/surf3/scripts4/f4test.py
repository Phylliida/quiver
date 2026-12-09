import sys, itertools, time
sys.path.insert(0, '.')
from qlib import *
from exceptional import Q
_f4 = {}
def fin4(M):
    C = canon(M)[0]
    r = _f4.get(C)
    if r is None:
        r = mclass(M, limit=5000) is not None; _f4[C] = r
    return r
def surv4(R):
    m = len(R); res = []
    def rec(ws):
        k = len(ws)
        if k == m:
            if any(ws): res.append(tuple(ws))
            return
        for x in range(-2, 3):
            ok = True
            for a in range(k):
                if not tri_ok(R[a][k], -x, ws[a]): ok = False; break
            if ok:
                w2 = ws + [x]
                for a in range(k):
                    for b in range(a + 1, k):
                        idx = [a, b, k]
                        M = [[R[i][j] for j in idx] + [-w2[i]] for i in idx]
                        M.append([w2[i] for i in idx] + [0])
                        M = tuple(tuple(r) for r in M)
                        if MODE(M, w2, a, b, k) and not fin4(M): ok = False; break
                    if not ok: break
            if ok: rec(ws + [x])
    rec([])
    return res
for name in sys.argv[1:]:
    t = time.time()
    print(name, len(survivors(Q[name])), len(surv4(Q[name])), '%.0fs' % (time.time() - t), flush=True)
