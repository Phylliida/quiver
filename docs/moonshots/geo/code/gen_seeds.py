"""canonical connected acyclic seeds (topologically ordered, entries in [0,R]) -> one JSON list per line"""
import sys, os, itertools, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import canon
from e1_forkless import connected
n, R, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
m = n * (n - 1) // 2
S = set()
for q in itertools.product(range(R + 1), repeat=m):
    if connected(q, n):
        S.add(canon(q, n))
with open(out, 'w') as f:
    for s in sorted(S):
        f.write(json.dumps(list(s)) + '\n')
print(len(S))
