# Extra case files for the JS 'auto' port tests:  python3 gen_cases.py
#   cases/cases_selftest49.jsonl  the 49 inputs of mutation_acyclic.selftest() (same order, same random seed)
#   cases/cases_big.jsonl         slow cases: triangle 0->1 (2), 1->2 (k), 2->0 (k+2) plus a path of length 1..3 at vertex 2,
#                                 k = 1000, 3000, 10000 (combinatorial_yes fails, SELECT needs ~6k descent steps), and a
#                                 rank-8 NO input whose zero tests refine rho to thousands of bits
#   cases/cases_tails.jsonl       cyclic triangle b01=1, b12=2, b20=2 with a pendant path at vertex 2, n = 10..14,
#                                 path oriented away from the triangle and alternating (run with MA_AUTO_SKIP=comb)
import sys, json, random, os
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from mutation_acyclic import from_upper, upper, mutate, is_connected, is_acyclic
H = os.path.dirname(os.path.abspath(__file__))
out = []
out.append((1, 2, -2, 0, -2, 2)); out.append((-1, 2, 0, 0, -2, -2)); out.append((2, -2, 2))
B0 = from_upper((2, 1, 0, 3, 1, 2)); B = B0
for k in (1, 3, 0, 2, 1): B = mutate(B, k)
out.append(upper(B))
for x in range(1, 5):
    for y in range(x, 5):
        for z in range(y, 5):
            for q in ((x, -z, y), (x, -y, z)): out.append(q)
rnd = random.Random(7)
for trial in range(6):
    n = 4
    while True:
        B0 = from_upper(tuple(rnd.randint(0, 3) for _ in range(n * (n - 1) // 2)), n)
        if is_connected(B0): break
    B = B0
    for _ in range(5): B = mutate(B, rnd.randrange(n))
    if is_acyclic(B): continue
    out.append(upper(B))
with open(os.path.join(H, 'cases', 'cases_selftest49.jsonl'), 'w') as f:
    for q in out: f.write(json.dumps(list(q)) + '\n')
print('selftest inputs:', len(out))
tails = []
for n in range(10, 15):
    for alt in (False, True):
        B = [[0] * n for _ in range(n)]
        def arr(i, j, w): B[i][j] = w; B[j][i] = -w
        arr(0, 1, 1); arr(1, 2, 2); arr(2, 0, 2)
        for i in range(2, n - 1):
            if alt and (i % 2): arr(i + 1, i, 1)
            else: arr(i, i + 1, 1)
        tails.append(upper(B))
with open(os.path.join(H, 'cases', 'cases_tails.jsonl'), 'w') as f:
    for q in tails: f.write(json.dumps(list(q)) + '\n')
print('tails:', len(tails))
big = [[0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 2, 0, -2, -1, 0, 0, 1, 1, -2, 0, 0, 2, 0, 1, 1]]
for k in (1000, 3000, 10000):
    for tail in (1, 2, 3):
        n = 3 + tail; B = [[0] * n for _ in range(n)]
        def arr(i, j, w): B[i][j] = w; B[j][i] = -w
        arr(0, 1, 2); arr(1, 2, k); arr(2, 0, k + 2)
        for i in range(2, n - 1): arr(i, i + 1, 1)
        big.append(list(upper(B)))
with open(os.path.join(H, 'cases', 'cases_big.jsonl'), 'w') as f:
    for q in big: f.write(json.dumps(list(q)) + '\n')
print('big:', len(big))
