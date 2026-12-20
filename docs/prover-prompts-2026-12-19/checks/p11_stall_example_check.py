# Check of the five-letter stall example in P11-REGULAR.md ("Keeping one regular variable fixed"): 8(d) matrix, order (0,2,3,4,1).
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import tup, orient, moves, lin_proper
from tlp_conj2 import tp_ok
from p11_heights_check import potentials, degrees
B = [[0,0,0,2,3],[0,0,1,1,-2],[0,-1,0,0,1],[-2,-1,0,0,2],[-3,2,-1,-2,0]]
O0 = (0,2,3,4,1); g = degrees(B, orient(B, O0))
def run(alpha, word, endlp):
    fr = {(tup(B), alpha)}
    for k in word:
        fr = {s2 for s in fr for s2 in moves(s[0], s[1], k)}
        if not fr: return 'stall'
    return 'lp' if any(lin_proper(*s) for s in fr) else 'nolp'
print('given order, (3,1,3,0):', run(orient(B, O0), (3,1,3,0), True), ' (3,1,3,0,4):', run(orient(B, O0), (3,1,3,0,4), True))
seen = set(); res = {}
for O in itertools.permutations(range(5)):
    a = orient(B, O)
    if a in seen or not tp_ok(B, list(O)): continue
    seen.add(a); p = potentials(B, a, g)
    if p is None: continue
    d = p[2] - p[1]; r = run(a, (3,1,3,0,4), True)
    res.setdefault(d, []).append(r)
for d in sorted(res): print('rel p2-p1 =', d, {x: res[d].count(x) for x in set(res[d])})
