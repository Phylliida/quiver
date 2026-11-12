"""E9: choice of s from the c-vector walls: s^2 = median of the positive values -lam_-(e_a)/lam_+(e_a) (times a small
generic factor), versus the solver grid (min / max over the grid)."""
import random, statistics, sys
import dlib
import mutation_acyclic as M
mp = dlib.mp
rng = random.Random(9); rows = []
for t in range(500):
    n = rng.choice([3, 4, 5, 6]); W = rng.choice([1, 2, 3, 5]); L = rng.choice([0, 1, 2, 4, 6, 8, 10, 12])
    B0 = dlib.rand_acyclic(n, W, rng); B, C, path = dlib.random_seed(B0, L, rng)
    if not M.is_connected(B) or max(abs(x) for r in B for x in r).bit_length() > 100: continue
    dlib.set_precision(B, C); sig = dlib.seed_order(B0, B, C); sp = dlib.Spec(B, sig)
    if sp.type != 'wild': continue
    grid = []
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < mp.mpf(10) ** -30: continue
        grid.append(dlib.descent_f(sp.U, Phi)[0]['steps'])
    walls = sorted(-b / a for a, b in zip(sp.lp, sp.lm) if a != 0 and -b / a > 0)
    if not walls: continue
    s2 = walls[len(walls) // 2] * mp.mpf('1.0137')
    st = dlib.descent_f(sp.U, sp.phi(mp.sqrt(s2)))[0]['steps']
    gm = mp.exp(sum(mp.log(w) for w in walls) / len(walls)) * mp.mpf('1.0137')
    st2 = dlib.descent_f(sp.U, sp.phi(mp.sqrt(gm)))[0]['steps']
    rows.append((n, min(grid), max(grid), statistics.mean(grid), st, st2))
print('instances', len(rows))
for n in range(3, 7):
    v = [r for r in rows if r[0] == n]
    if not v: continue
    print('n=%d: grid min %.1f mean %.1f max %.1f | median-wall s: mean %.1f (<= grid min in %d%%, max excess over min %d) | geo-mean s: mean %.1f' % (
        n, statistics.mean(r[1] for r in v), statistics.mean(r[3] for r in v), statistics.mean(r[2] for r in v),
        statistics.mean(r[4] for r in v), 100 * sum(1 for r in v if r[4] <= r[1]) // len(v), max(r[4] - r[1] for r in v),
        statistics.mean(r[5] for r in v)))
