import sys, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import mutation_acyclic as M
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
for name, B in (('FN Q', M.from_upper((1, 2, -2, 0, -2, 2))), ("FN Q'", M.from_upper((-1, 2, 0, 0, -2, -2))),
                ('forkless B1', [[0,-2,-18,21],[2,0,-13,-9],[18,13,0,-6],[-21,9,6,0]]),
                ('forkless B2', [[0,-2,-9,23],[2,0,-15,-10],[9,15,0,-6],[-23,10,6,0]])):
    t0 = time.time(); r = M.decide(B, verify=False); t1 = time.time()
    o, why = selected_order(B)
    print(name, 'decide', r.answer, '%.2fs' % (t1 - t0), 'SELECT', why, o, 'vortex', M.vortex_filter(B), 'subq', M.subquiver_filter(B), flush=True)
rng = random.Random(3); tl = {}; t0 = time.time(); cnt = 0
for t in range(400):
    n = 5; B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n): x = rng.randint(-3, 3); B[i][j] = x; B[j][i] = -x
    if not M.is_connected(B): continue
    o, why = selected_order(B)
    if o is None: continue
    if M.vortex_filter(B) is not None or M.subquiver_filter(B) is not None: tl['filtered NO'] = tl.get('filtered NO', 0) + 1; continue
    a = M.decide(B, verify=False).answer; tl[a] = tl.get(a, 0) + 1; cnt += 1
print('n=5 random passing SELECT, unfiltered:', tl, '%.1fs' % (time.time() - t0))
