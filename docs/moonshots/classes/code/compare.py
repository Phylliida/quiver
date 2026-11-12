"""(d) compare decide_onedesc with the Corollary 7.4 version (tools/cmp_cls.decide_tp) and stored answers.
usage: python3 compare.py SET [timeout]   SET in selftest r4b2 r4b3 disc r5 tails rand5 rand6 rand7
Output lines: JSON per case; final SUMMARY line."""
import sys, json, time, signal, random, itertools
ARGS = sys.argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from cmp_cls import decide_tp
from onedesc import decide_onedesc, decide_onedesc_v2
from multiprocessing import Pool
D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'

class TO(Exception): pass
def _h(*a): raise TO()

def timed(f, B, tmax):
    signal.signal(signal.SIGALRM, _h); signal.alarm(tmax); t = time.time()
    try: r = f(B)
    except TO: r = 'TIMEOUT'
    finally: signal.alarm(0)
    return r, round(time.time() - t, 3)

def tail_quiver(tri, tail, orients):
    n = 3 + tail; B = [[0] * n for _ in range(n)]
    a, b, c = tri; B[0][1], B[1][2], B[2][0] = a, b, c
    for i in range(tail):
        u, v = (2 + i, 3 + i); B[u][v] = 1 if orients[i] else -1
    for i in range(n):
        for j in range(n):
            if B[i][j]: B[j][i] = -B[i][j]
    return B

def rand_yes(n, W, L, seed):
    rnd = random.Random(seed)
    while True:
        Q = M.from_upper(tuple(rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), n)
        if not M.is_connected(Q): continue
        B = Q
        for _ in range(L): B = M.mutate(B, rnd.randrange(n))
        if not M.is_acyclic(B) and max(abs(x) for r in B for x in r) <= 40: return B

def work(args):
    name, B, ref, tmax, skip_tp = args
    a1, t1 = timed(lambda X: decide_onedesc_v2(X), B, tmax)
    st = None
    if a1 != 'TIMEOUT': a1, st = a1
    if skip_tp: a2, t2 = None, None
    else: a2, t2 = timed(decide_tp, B, tmax)
    stc = [s for _, s in st] if st else None
    return dict(name=name, u=M.upper(B), n=len(B), ref=ref, one=a1, t_one=t1, tp=a2, t_tp=t2,
                classes=[s['classes'] for s in stc] if stc else None,
                descents=[s['descents'] for s in stc] if stc else None,
                chambers=[s['chambers'] for s in stc] if stc else None,
                rule=[s.get('rule') for s in stc] if stc else None,
                why=[w for w, _ in st] if st else None)

if __name__ == '__main__':
    S = ARGS[0]; tmax = int(ARGS[1]) if len(ARGS) > 1 else 300; skip_tp = len(ARGS) > 2 and ARGS[2] == 'skiptp'
    jobs = []
    if S in ('selftest', 'r4b2', 'r4b3', 'disc'):
        for l in open(D + 'py_%s.jsonl' % S):
            r = json.loads(l); jobs.append((S, M.from_upper(tuple(r['u'])), r['answer'], tmax, skip_tp))
    elif S == 'r5':
        for l in open(D + 'cases_r5.jsonl'):
            u = json.loads(l); jobs.append((S, M.from_upper(tuple(u)), None, tmax, skip_tp))
    elif S == 'tails':
        for tri in [(1, 2, 2), (1, 3, 3), (2, 2, 1), (2, 2, 2), (1, 2, 3)]:
            for t in range(2, 6):
                for o in itertools.product((0, 1), repeat=t):
                    if t >= 4 and o not in [(0,) * t, (1,) * t, tuple(i % 2 for i in range(t))]: continue
                    jobs.append(('tail%s_%d' % (''.join(map(str, tri)), t), tail_quiver(tri, t, o), 'YES' if tri != (2, 2, 2) else None, tmax, skip_tp))
    elif S.startswith('rand'):
        n = int(S[4:]); cnt = {5: 40, 6: 30, 7: 12, 8: 8}[n]
        for i in range(cnt):
            jobs.append((S, rand_yes(n, 2, n + 2, 1000 * n + i), 'YES', tmax, skip_tp))
    bad = 0; tot1 = tot2 = 0.0; to1 = to2 = 0; res = []
    with Pool(8) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r), flush=True); res.append(r)
            if r['ref'] and r['one'] not in ('TIMEOUT', r['ref']): bad += 1; print('DISAGREE one vs ref', r['u'], flush=True)
            if r['tp'] not in (None, 'TIMEOUT') and r['one'] != 'TIMEOUT' and r['tp'] != r['one']: bad += 1; print('DISAGREE one vs tp', r['u'], flush=True)
            if r['one'] == 'TIMEOUT': to1 += 1
            else: tot1 += r['t_one']
            if r['tp'] == 'TIMEOUT': to2 += 1
            elif r['tp'] is not None: tot2 += r['t_tp']
    print('SUMMARY', S, 'cases', len(res), 'disagreements', bad, 'onedesc: sum t', round(tot1, 1), 'max t',
          max([r['t_one'] for r in res if r['one'] != 'TIMEOUT'] or [0]), 'timeouts', to1,
          '| tp: sum t', round(tot2, 1), 'max t', max([r['t_tp'] for r in res if r['tp'] not in (None, 'TIMEOUT')] or [0]), 'timeouts', to2, flush=True)
