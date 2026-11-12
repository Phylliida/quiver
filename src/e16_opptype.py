"""For each CONGRUENT pair in an e15b output file: verify g^T U_a g = U_b in Python, and classify:
   same reflection class (should not happen), opposite type (refl_class(a) == refl_class(-b)), or GENUINE (neither)."""
import sys, re
sys.path.insert(0, 'src')
from acyc import *
def U(a):
    return [[1, -a[0], -a[1], -a[2]], [0, 1, -a[3], -a[4]], [0, 0, 1, -a[5]], [0, 0, 0, 1]]
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def tr(A): return [list(r) for r in zip(*A)]
def det(M):
    import fractions
    M = [[fractions.Fraction(x) for x in r] for r in M]; d = 1
    for i in range(4):
        p = next((r for r in range(i, 4) if M[r][i] != 0), None)
        if p is None: return 0
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, 4):
            f = M[r][i] / M[i][i]
            M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return d
cnt = {'same': 0, 'opp': 0, 'GENUINE': 0, 'bad': 0}; maxg = 0
for line in open(sys.argv[1]):
    if not line.startswith('CONGRUENT'): continue
    m = re.match(r'CONGRUENT: \[(.*?)\] ~ \[(.*?)\]  f=(.*?)  g=\[(.*)\]', line.strip())
    a = tuple(int(x) for x in m.group(1).split(',')); b = tuple(int(x) for x in m.group(2).split(','))
    try:
        g = [[int(x) for x in r.split(',')] for r in m.group(4).split(';')]
        ok = mul(mul(tr(g), U(a)), g) == U(b) and abs(det(g)) == 1
        maxg = max(maxg, max(abs(x) for r in g for x in r))
    except Exception as e:
        ok = None   # truncated line
    ra, rb, rbo = refl_class(a), refl_class(b), refl_class(tuple(-x for x in b))
    typ = 'same' if ra == rb else ('opp' if ra == rbo else 'GENUINE')
    cnt[typ] += 1
    if ok is False: cnt['bad'] += 1
    if typ != 'opp' or ok is not True: print(typ, a, b, 'cert', ok, m.group(3))
print(sys.argv[1], cnt, 'max |g entry| among parsed', maxg)
