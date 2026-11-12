"""Generate YES inputs: random acyclic seed (entries in [lo,R], prob pzero of 0), random walk of length L, unfork to root.
Writes jsonl {u, ans:'YES', L, R}. Keeps only connected non-acyclic non-fork roots, dedup.
usage: python3 gen_walk.py n R Lmin Lmax count seed out.jsonl [pzero]"""
import sys, json, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import random_acyclic, random_walk, unfork, is_acyclic, is_fork, mat
from e1_forkless import connected

n, R, Lmin, Lmax, count, seed, outf = [int(x) for x in sys.argv[1:7]] + [sys.argv[7]]
pz = float(sys.argv[8]) if len(sys.argv) > 8 else 0.0
rng = random.Random(seed)
seen = set()
with open(outf, 'w') as f:
    tries = 0
    while len(seen) < count and tries < 50 * count:
        tries += 1
        q0 = random_acyclic(n, R, rng, pzero=pz)
        if not connected(q0, n):
            continue
        L = rng.randint(Lmin, Lmax)
        q, _ = random_walk(q0, n, L, rng)
        u = unfork(q, n)
        if u['status'] != 'nonfork':
            continue
        x = u['root']
        if is_acyclic(x, n) or x in seen:
            continue
        seen.add(x)
        f.write(json.dumps(dict(u=list(x), ans='YES', L=L, R=R)) + '\n')
print('wrote', len(seen))
