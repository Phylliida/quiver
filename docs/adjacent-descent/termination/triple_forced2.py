import sys, random
from mpmath import mp, mpf, sqrt
sys.path.insert(0, '.')
from triple_forced import run
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); mp.dps = 40
gl = []; capped = {'greedy': 0, 'minstep': 0}; mixed_long = 0
for t in range(N):
    coef = [(rng.randint(-30, 30), rng.randint(-30, 30), rng.randint(-30, 30)) for i in range(3)]
    P = tuple(a + b * sqrt(2) + c * sqrt(3) for a, b, c in coef)
    g = run(P, 'greedy', 5000)[0]; m = run(P, 'minstep', 5000)[0]
    gl.append(g); capped['greedy'] += g == 5000; capped['minstep'] += m == 5000
print('greedy max', max(gl), 'mean', sum(gl) / len(gl), 'capped', capped)
