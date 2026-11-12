"""(d) polydecide (SIGNPASS selection, no class enumeration) vs onedesc v2 (all classes) vs stored answers.
usage: python3 compare3.py SET [timeout]; SET in selftest r4b2 r4b3 r5 tails bigtails rand5 rand6 rand7 rand8"""
import sys, json, time, signal, itertools
ARGS = sys.argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from compare import timed, tail_quiver, rand_yes, D
from onedesc import decide_onedesc_v2
from polydecide import decide_poly
from multiprocessing import Pool

def work(args):
    name, B, ref, tmax = args
    a1, t1 = timed(decide_poly, B, tmax); st1 = None
    if a1 != 'TIMEOUT': a1, st1 = a1
    a2, t2 = timed(decide_onedesc_v2, B, tmax); st2 = None
    if a2 != 'TIMEOUT': a2, st2 = a2
    return dict(name=name, u=M.upper(B), n=len(B), ref=ref, poly=a1, t_poly=t1,
                path=[s.get('path') for _, s in st1] if st1 else None,
                v2=a2, t_v2=t2, classes=[s['classes'] for _, s in st2] if st2 else None,
                rule=[s.get('rule') for _, s in st2] if st2 else None)

if __name__ == '__main__':
    S = ARGS[0]; tmax = int(ARGS[1]) if len(ARGS) > 1 else 300; jobs = []
    if S in ('selftest', 'r4b2', 'r4b3', 'disc'):
        for l in open(D + 'py_%s.jsonl' % S):
            r = json.loads(l); jobs.append((S, M.from_upper(tuple(r['u'])), r['answer'], tmax))
    elif S == 'r5':
        for l in open(D + 'cases_r5.jsonl'): jobs.append((S, M.from_upper(tuple(json.loads(l))), None, tmax))
    elif S == 'tails':
        for tri in [(1, 2, 2), (1, 3, 3), (2, 2, 1), (1, 2, 3), (2, 3, 3)]:
            for t in range(1, 6):
                for o in itertools.product((0, 1), repeat=t):
                    if t >= 3 and o not in [(0,) * t, (1,) * t, tuple(i % 2 for i in range(t))]: continue
                    jobs.append(('tail%d' % t, tail_quiver(tri, t, o), 'YES', tmax))
    elif S == 'bigtails':
        for tri in [(1, 2, 2), (2, 2, 1), (1, 3, 3)]:
            for t in (6, 7, 8, 9, 10):
                for o in [(0,) * t, tuple(i % 2 for i in range(t))]:
                    jobs.append(('tail%d' % t, tail_quiver(tri, t, o), 'YES', tmax))
    elif S.startswith('rand'):
        n = int(S[4:]); cnt = {5: 40, 6: 30, 7: 16, 8: 10}[n]
        for i in range(cnt): jobs.append((S, rand_yes(n, 2, n + 2, 1000 * n + i), 'YES', tmax))
    bad = 0; res = []
    with Pool(8) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r), flush=True); res.append(r)
            for key in ('poly', 'v2'):
                if r['ref'] and r[key] not in ('TIMEOUT', r['ref']): bad += 1; print('DISAGREE', key, 'vs ref', r['u'], flush=True)
            if 'TIMEOUT' not in (r['poly'], r['v2']) and r['poly'] != r['v2']: bad += 1; print('DISAGREE poly vs v2', r['u'], flush=True)
    def summ(key):
        ok = [r['t_' + key] for r in res if r[key] != 'TIMEOUT']
        return 'sum t %.1f max t %.2f timeouts %d' % (sum(ok), max(ok or [0]), len(res) - len(ok))
    from collections import Counter
    paths = Counter(str(r['path']) for r in res)
    print('SUMMARY', S, 'cases', len(res), 'disagreements', bad, '| poly:', summ('poly'), '| v2:', summ('v2'), '| poly paths', dict(paths), flush=True)
