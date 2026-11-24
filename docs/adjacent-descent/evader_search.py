# usage: python3 evader_search.py SEED TIME_LIMIT_S CAP   (needs front_pattern.py from the same dir; edit the src path)
import random, sys, itertools, time
from collections import Counter
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/front_pattern.py').read()
exec('def gram' + src.split('def gram', 1)[1].split('stats = Counter()')[0])
def possig(M):
    tr = M[0][0]+M[1][1]+M[2][2]
    m2 = M[0][0]*M[1][1]-M[0][1]**2 + M[0][0]*M[2][2]-M[0][2]**2 + M[1][1]*M[2][2]-M[1][2]**2
    det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2) - M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2]) + M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
    co = [c for c in [1, -tr, m2, -det] if c != 0]
    return sum(1 for a, b in zip(co, co[1:]) if a*b < 0)
def tsfire(G, n):
    A = [[G[i][j] + G[j][i] if i != j else 2 for j in range(n)] for i in range(n)]
    return any(possig([[A[a][b] for b in T] for a in T]) <= 1 for T in itertools.combinations(range(n), 3))
rng = random.Random(int(sys.argv[1])); TL = float(sys.argv[2]); CAP = int(sys.argv[3])
t0 = time.time(); stats = Counter(); ev = []
while time.time() - t0 < TL:
    n = rng.choice([4, 5, 6, 7]); W = rng.choice([2, 3, 4])
    U = [[1 if i == j else (rng.randint(-W, W) if j > i else 0) for j in range(n)] for i in range(n)]
    psi = [rng.uniform(0.3, 3.0) * rng.choice([1, -1]) for _ in range(n)]
    if any(abs(abs(psi[i]) - abs(psi[j])) < 0.02 or abs(abs(psi[i]) - 2*abs(psi[j])) < 0.02 for i in range(n) for j in range(n) if i != j): stats['neartie_skip'] += 1; continue
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*psi[k] for k in range(n)) < 0 else v for v in C]
    fired = None; res = 'cap'
    for st in range(CAP):
        nxt, info, G = step(C, U, psi, n)
        if pairfire(C, G, psi, n) or tsfire(G, n): fired = st; break
        if nxt is None: res = 'halt'; break
        C = nxt
    stats['fired' if fired is not None else res] += 1
    if fired is None and st >= 300: ev.append((st, res, U, [round(x, 4) for x in psi]))
print(dict(stats), 'time %.0fs' % (time.time() - t0))
for e in sorted(ev, key=lambda x: -x[0])[:10]: print(e)
