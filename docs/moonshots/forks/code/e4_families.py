"""E4: combinatorial decider on deep YES families (affine translations, cf. descent/code/e2_affine.py) and Theorem-L triangles."""
import sys, time
from fk import *
from fdecide import decide_comb
CASES = {
  'K2+1':   ((2, 1, 1), (0, 1)),
  'K2+2':   ((2, 1, 0, 1, 1, 1), (0, 1)),
  'A2t+1':  ((1, 1, 1, 1, 0, 1), (0, 1, 2)),
  'A2t+1b': ((1, 1, 2, 1, 0, 0), (0, 1, 2)),
  'A3t+1':  ((1, 0, 1, 1, 1, 0, 0, 1, 0, 1), (0, 1, 2, 3)),
  'K3+1':   ((3, 1, 1), (0, 1)),
  'K3+2':   ((3, 1, 0, 1, 1, 1), (0, 1)),
}
ks = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [1, 2, 4, 8, 16, 32, 64]
for name, (up, S) in CASES.items():
    n = nverts(up)
    for k in ks:
        q = mutate_seq(up, list(S) * k, n)
        if M(q) > 10 ** 40: break
        t = time.time()
        r = decide_comb(q, n, limit=3 * 10 ** 6, timeout=600)
        print('%-7s k=%3d M=%-8d answer=%-4s visited=%-7s depth=%-4s pathlen=%-5s walk=%d %.2fs' % (
            name, k, M(q), r['answer'], r.get('visited'), r.get('depth'), len(r.get('path', [])) if r['answer'] == 'YES' else '-',
            len(S) * k, time.time() - t), flush=True)
