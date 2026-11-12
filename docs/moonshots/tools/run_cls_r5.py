"""tp mode on the rank-5 cases in r5/ and r5b/ (per-case timeout); compare with stored py/js outputs when present."""
import sys, json, glob, os, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from cmp_cls import decide_tp
import mutation_acyclic as M
from multiprocessing import Pool
S = '/home/bepis/math/quiver-mutation/docs/moonshots/tools'
def stored(path):
    try:
        t = open(path).read().strip()
        return json.loads(t.splitlines()[-1])['answer'] if t else None
    except Exception: return None
def work(f):
    base = f[:-6]; u = json.loads(open(f).read().strip().splitlines()[0]); u = u['u'] if isinstance(u, dict) else u
    ref = stored(base + '.py.out') or stored(base + '.js.out')
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(300); t = time.time()
    try: a = decide_tp(M.from_upper(tuple(u)))
    except TimeoutError: a = 'TIMEOUT'
    signal.alarm(0)
    return os.path.basename(os.path.dirname(f)) + '/' + os.path.basename(base), u, ref, a, round(time.time() - t, 1)
if __name__ == '__main__':
    files = sorted(glob.glob(S + '/r5/c*.jsonl')) + sorted(glob.glob(S + '/r5b/c*.jsonl'))
    seen = set(); fl = []
    for f in files:
        u = open(f).read().strip().splitlines()[0]
        if u not in seen: seen.add(u); fl.append(f)
    print('cases', len(fl), flush=True); bad = 0; times = []
    with Pool(12) as pool:
        for name, u, ref, a, dt in pool.imap_unordered(work, fl, chunksize=1):
            times.append(dt); flag = '' if ref is None or ref == a else '  <-- DISAGREE'
            if flag: bad += 1
            print(name, u, 'stored', ref, 'tp', a, dt, 's' + flag, flush=True)
    print('SUMMARY cases', len(fl), 'disagreements', bad, 'tp max', max(times), 'tp sum', round(sum(times), 1), flush=True)
