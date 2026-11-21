import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from iso_block import block_from
import proot, mutation_acyclic as M
tally = {}
for line in open(sys.argv[1]):
    vals = eval(line.split('G ')[1].split(' per')[0]); k = 6; G = block_from(vals, k)
    B = [[G[j][i] - G[i][j] for j in range(k)] for i in range(k)]
    try: ans = M.decide(B, verify=False).answer
    except Exception: ans = 'exc'
    A, vs = proot.norm2_in_P(G)
    orb = proot.mod2_orbit([[int(A[i, j]) for j in range(k)] for i in range(k)])
    maybe = [v for v in vs if tuple(x % 2 for x in v) in orb]
    key = (ans, 'clean' if not maybe else 'rootsP')
    tally[key] = tally.get(key, 0) + 1
    if ans != 'YES' or not maybe: print(key, vals, flush=True)
print(sys.argv[1], tally)
