"""sanity test of 'Theorem A': every acyclic-type (obtuse) matrix in the B_4^± orbit of the Euler matrix of an acyclic quiver Q_a
is the Euler matrix of a quiver reflection-equivalent to Q_a.   usage: e18a_orbit_acyc.py cap nodelimit"""
import sys, subprocess, os
sys.path.insert(0, 'src')
from acyc import refl_class
cap, limit = sys.argv[1], sys.argv[2]
tests = [(1,1,1,1,1,1), (2,1,1,1,1,2), (1,0,1,1,0,1), (1,1,0,0,1,1), (2,2,0,0,2,2), (1,2,3,1,2,1), (0,2,4,5,1,1), (0,1,5,4,2,1),
         (0,0,3,5,0,5), (0,0,3,5,1,3), (0,1,3,4,1,1), (0,1,4,3,1,1), (2,0,3,1,0,2), (1,0,2,3,0,1), (2,3,0,0,2,2), (3,1,2,2,1,3)]
for a in tests:
    env = dict(os.environ, DUMP_ACYC='1')
    out = subprocess.run(['./braidflood', cap, limit] + [str(-x) for x in a], input='', capture_output=True, text=True, env=env).stdout
    cls0 = refl_class(a)
    seen = {}
    for line in out.splitlines():
        if line.startswith('A '):
            b = tuple(int(t) for t in line.split()[1:])
            seen[b] = refl_class(b)
    bad = [b for b, c in seen.items() if c != cls0]
    last = out.splitlines()[-1] if out else ''
    print(a, 'obtuse orbit elements:', len(seen), 'distinct classes:', len(set(seen.values())), 'NOT refl-equivalent:', len(bad), bad[:4], '|', last)
