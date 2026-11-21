import sys, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import mutation_acyclic as M
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
rng = random.Random(1)
def planted(n, W, tri):
    B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
    v = rng.sample(range(n), 3); a, b, c = tri
    for (i, j, w) in ((v[0], v[1], a), (v[1], v[2], b), (v[2], v[0], c)): B[i][j] = w; B[j][i] = -w
    return B
for n in (4, 5, 6):
    tally = {}; t0 = time.time()
    for t in range(60):
        B = planted(n, 2, rng.choice([(2,2,2),(3,3,3),(2,3,3),(3,3,4),(2,2,2)]))
        if not M.is_connected(B): continue
        try: order, why = selected_order(B)
        except Exception as e: why = 'exc ' + type(e).__name__
        tally[why] = tally.get(why, 0) + 1
    print(n, tally, '%.1fs' % (time.time() - t0), flush=True)
