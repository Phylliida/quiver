"""test the fixed-point iteration O -> O_G, G = positive set of lam^O (cut form), for finding the sign-passing class."""
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from signpass import *
def cutform(B, G):
    n = len(B); O = set()
    for u in range(n):
        for v in range(n):
            if B[u][v] > 0:
                O.add((v, u) if (u not in G and v in G) else (u, v))
    return frozenset(O)
def run(B):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return None
    cls = flip_class(B, lam0); od = M.ExactOrder(B, cls[0]['lam'])
    if od.type != 'wild': return None
    Z = zvectors(B, cls[0]['lam'], od); idx = {c['O']: i for i, c in enumerate(cls)}; res = {}
    for tag in '+-':
        z0, r = Z[tag]
        sp = [i for i, c in enumerate(cls) if violations(B, c['O'], signs(B, c['O'], c['k'], z0, r)) == 0]
        ok = 0; fails = 0
        for st in range(len(cls)):
            cur = st; seen = set()
            while cur not in seen:
                seen.add(cur); c = cls[cur]; eps = signs(B, c['O'], c['k'], z0, r)
                G = {x for x in range(n) if eps[x] > 0}
                nxt = [idx[O] for O in (cutform(B, G), cutform(B, set(range(n)) - G)) if O in idx]
                if not nxt: break
                cur = nxt[0] if nxt[0] != cur or len(nxt) == 1 else nxt[-1]
                if cur in sp: break
            ok += cur in sp
        res[tag] = (len(cls), len(sp), ok)
    return res
if __name__ == '__main__':
    from compare import tail_quiver
    tests = [[[0,1,-2,0,0],[-1,0,2,0,0],[2,-2,0,-1,0],[0,0,1,0,-1],[0,0,0,1,0]], tail_quiver((1,2,2),5,(0,0,0,0,0)), M.from_upper((3, -6, 0, 17, 0, -3))]
    D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'
    for l in list(open(D + 'py_r4b3.jsonl'))[::4]:
        r = json.loads(l); B = M.from_upper(tuple(r['u']))
        if r['answer'] == 'YES' and M.is_connected(B) and not M.is_acyclic(B): tests.append(B)
    for B in tests: print(M.upper(B), run(B), flush=True)
