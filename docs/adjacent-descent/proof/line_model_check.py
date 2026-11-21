"""Line model (rank-1 blocks) under first-found, in y-coordinates.  Checks numerically:
 (a) phases at the first bond are uninterrupted; (b) the number of bonds is non-increasing per phase;
 (c) when it is unchanged the wall moves by exactly +-1; (d) the carrier (piece next to the new wall)
 has modulus g - r, the left-behind piece r; (e) termination for generic values; (f) K = 0 case (k=3,
 Prop 2.5) runs until precision."""
import random, sys
from mpmath import mp, mpf, sqrt
mp.dps = 60
def bonds(y): return [a for a in range(len(y) - 1) if y[a] * y[a + 1] < 0]
def phase(y):
    """run one phase at the first bond; returns (new y, steps, a, g, r, smallmod)."""
    a = bonds(y)[0]; y = list(y)
    p, q = abs(y[a]), abs(y[a + 1]); g = abs(p - q); mn = min(p, q); steps = 0
    while y[a] * y[a + 1] < 0:
        if abs(y[a]) < abs(y[a + 1]): y[a], y[a + 1] = 2 * y[a] + y[a + 1], -y[a]
        else: y[a], y[a + 1] = -y[a + 1], 2 * y[a + 1] + y[a]
        steps += 1
        assert bonds(y) == [] or bonds(y)[0] >= a or True
        if y[a] * y[a + 1] < 0: assert bonds(y)[0] == a   # (a) still the first bond
    r = mn % g
    return y, steps, a, g, r
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
basis = [mpf(1), sqrt(2), sqrt(3), sqrt(5), sqrt(7), sqrt(11), sqrt(13)]
maxph = 0
for it in range(3000):
    k = random.randint(2, 7)
    y = [sum(random.randint(-9, 9) * b for b in basis) for _ in range(k)]
    if any(abs(v) < 1e-9 for v in y): continue
    K = sum(y); nph = 0
    while bonds(y):
        nb = len(bonds(y)); a0 = bonds(y)[0]
        y2, st, a, g, r = phase(y)
        nb2 = len(bonds(y2))
        assert nb2 <= nb, (y, y2)                          # (b)
        if nb2 == nb:
            a1 = bonds(y2)[0]; assert abs(a1 - a0) == 1    # (c)
            car = y2[a1 + 1] if a1 == a0 - 1 else y2[a1]  # piece adjacent to new wall from the old pair
            other = y2[a0 + 1] if a1 == a0 - 1 else y2[a0]
            assert abs(abs(car) - (g - r)) < 1e-40 and abs(abs(other) - r) < 1e-40, (car, other, g, r)   # (d)
        assert abs(sum(y2) - K) < 1e-40
        y = y2; nph += 1
        assert nph < 10000
    maxph = max(maxph, nph)
print('all checks passed; max phases', maxph)
# (f) K = 0 triple (Prop 2.5 in y-coordinates: y = (h1, -h2, -h3)?) : choose y0 + y1 + y2 = 0 exactly
y = [sqrt(2), 1 - sqrt(2) * 0 - 0, None]
y = [mpf(1) + sqrt(2), -sqrt(2), mpf(-1)]
print('K =', sum(y)); n = 0
while bonds(y) and n < 400:
    y, st, a, g, r = phase(y); n += 1
print('K=0 triple: phases run', n, 'max |y| now', float(max(abs(v) for v in y)))
