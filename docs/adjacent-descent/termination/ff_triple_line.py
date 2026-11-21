"""Prop. 9.2 test: isolated Markov block (line model) under the first-found order.
Points P1,P2,P3 (signed); a same-sign adjacent pair moves (replace the farther point F by 2N-F, the near
value N moving into F's slot); first-found examines (1,2) before (2,3).  K = P1-P2+P3 invariant."""
import random, sys
from mpmath import mp, mpf
def run(P, cap=100000):
    P = list(P); steps = 0
    while steps < cap:
        moved = False
        for i in (0, 1):
            a, b = P[i], P[i + 1]
            if a * b > 0 and abs(a) != abs(b):
                if abs(a) > abs(b): P[i], P[i + 1] = b, 2 * b - a      # sigma^-1: far = slot i
                else: P[i], P[i + 1] = 2 * a - b, a                    # sigma: far = slot i+1
                moved = True; break
        if not moved: return steps
        steps += 1
    return None
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
diff = 0; mx = 0; capped = 0; N = 3000
for t in range(N):
    r = [rng.uniform(-3, 3) for _ in range(3)]
    out = []
    for d in (30, 60, 120):
        mp.dps = d; out.append(run([mpf(repr(x)) for x in r]))
    if out[0] != out[1] or out[1] != out[2]: diff += 1
    if None in out: capped += 1
    else: mx = max(mx, out[2])
print('K != 0 random triples:', N, 'precision-dependent:', diff, 'capped:', capped, 'max steps:', mx)
# K = 0: P2 = P1 + P3 with irrational ratio
res = []
for t in range(5):
    out = []
    for d in (30, 60, 120):
        mp.dps = d; a = mp.sqrt(2) * (t + 1); c = -mp.sqrt(3) / (t + 2); out.append(run([a, a + c, c], cap=20000))
    res.append(out)
print('K = 0 triples (steps at dps 30/60/120):', res)
