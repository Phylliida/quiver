"""classes Finding 1(i): the classes (acyclic orientations) of Lambda(B) form exactly one source/sink flip class."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
rng = random.Random(int(sys.argv[1])); ok = bad = empty = 0
for t in range(int(sys.argv[2])):
    n = rng.choice([3, 4, 5, 6]); B = rand_acyclic(n, 2, rng)
    for _ in range(rng.randint(1, 6)): B = mutate(B, rng.randrange(n))
    cls = set(orientation(B, o) for o in Lambda_classes(B))
    if not cls: empty += 1; continue
    start = next(iter(cls)); seen = {start}; st = [start]
    while st:
        O = st.pop(); 
        for x in range(n):
            out_ = [e for e in O if e[0] == x]; in_ = [e for e in O if e[1] == x]
            if in_ and out_: continue
            if not in_ and not out_: continue
            O2 = frozenset((b, a) if x in (a, b) else (a, b) for (a, b) in O)
            if O2 not in seen: seen.add(O2); st.append(O2)
    if seen == cls: ok += 1
    else: bad += 1; print('mismatch', upper(B), len(seen), len(cls))
print('ok', ok, 'bad', bad, 'Lambda empty', empty)
