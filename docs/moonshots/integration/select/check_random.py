"""decide() with SELECT vs the old class search (SELECT disabled), random connected quivers n = 6..10, |b| <= 2,
with and without the combinatorial path; per-call alarm.   Usage: python3 check_random.py COUNT_PER_N [seed]"""
import sys, time, random, signal, os
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from multiprocessing import Pool
M.combinatorial_yes = lambda B, budget=400: None
class TO(Exception): pass
def _h(*a): raise TO()
def run(B, T):
    signal.signal(signal.SIGALRM, _h); signal.alarm(T); t = time.time()
    try: r = M.decide(B); return r.answer, time.time() - t, r.reason[:60], r.stats.get('select')
    except TO: return 'TIMEOUT', T, '', None
    finally: signal.alarm(0)
def work(item):
    n, seed = item; rnd = random.Random(seed)
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rnd.random() < 0.45: w = rnd.choice((-2, -1, -1, 1, 1, 2)); B[i][j], B[j][i] = w, -w
        if M.is_connected(B) and not M.is_acyclic(B): break
    if rnd.random() < 0.5:                                  # half: mutations of acyclic-ish quivers, for more YES
        for i in range(n):
            for j in range(i + 1, n): B[i][j] = abs(B[i][j]); B[j][i] = -B[i][j]
        for _ in range(rnd.randint(2, 6)): B = M.mutate(B, rnd.randrange(n))
        if max(abs(x) for r in B for x in r) > 12: B = M.mutate(B, 0)
    a = run(B, 60); sel = M._select; M._select = lambda *x, **k: None
    try: b = run(B, 60)
    finally: M._select = sel
    return n, M.upper(B), a, b
if __name__ == '__main__':
    cnt = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    items = [(n, seed * 100000 + n * 1000 + k) for n in range(6, 11) for k in range(cnt)]
    bad = 0; st = {}
    with Pool(6) as p:
        for n, u, a, b in p.imap_unordered(work, items):
            d = st.setdefault(n, dict(cnt=0, yes=0, no=0, tsel=0.0, told=0.0, tmsel=0.0, tmold=0.0, to_old=0, to_sel=0, fb=0))
            d['cnt'] += 1; d['yes' if a[0] == 'YES' else 'no'] += 1; d['tsel'] += a[1]; d['told'] += b[1]
            d['tmsel'] = max(d['tmsel'], a[1]); d['tmold'] = max(d['tmold'], b[1]); d['fb'] += a[3] == 0
            if a[0] == 'TIMEOUT': d['to_sel'] += 1; print('TIMEOUT-SELECT', u, b[0], flush=True)
            if b[0] == 'TIMEOUT': d['to_old'] += 1
            if 'TIMEOUT' not in (a[0], b[0]) and a[0] != b[0]: bad += 1; print('DISAGREE', u, a, b, flush=True)
    for n in sorted(st):
        d = st[n]; print('n=%d cnt %d yes %d no %d | select sum %.1fs max %.2fs to %d fb %d | old sum %.1fs max %.2fs to %d' % (
            n, d['cnt'], d['yes'], d['no'], d['tsel'], d['tmsel'], d['to_sel'], d['fb'], d['told'], d['tmold'], d['to_old']))
    print('RANDOM SUMMARY disagreements', bad)
