"""decide() (auto) vs the forks agent's combinatorial answers (YES certified / NO proved) and Rust answers for NO*."""
import sys, json, time, signal, glob
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M, os
from multiprocessing import Pool
_skip = os.environ.get('MA_AUTO_SKIP', '').split(',')     # same test knobs as rust/tests/run_py_auto.py
if 'comb' in _skip: M.combinatorial_yes = lambda B, budget=400: None
if 'vortex' in _skip: M.vortex_filter = lambda B: None
if 'sub3' in _skip:
    _sqf = M.subquiver_filter
    M.subquiver_filter = lambda B, sizes=(3,): None if tuple(sizes) == (3,) else _sqf(B, sizes)
F = '/home/bepis/math/quiver-mutation/docs/moonshots/forks/out/'
def load(path):
    try: return [json.loads(l) for l in open(path)]
    except FileNotFoundError: return []
def refs(main, extra):
    ex = {}
    for p in extra:
        for r in load(p):
            if not isinstance(r, dict): continue
            a = r.get('answer') or r.get('rust') or ('NO' if r.get('cert') else None)
            if a in ('YES', 'NO'): ex[tuple(r['u'])] = a
    out = []
    for r in load(main):
        a = r.get('ans') or r.get('comb'); u = tuple(r['u'])
        if a not in ('YES', 'NO'): a = r.get('rust') if r.get('rust') in ('YES', 'NO') else ex.get(u, 'UNKNOWN')
        out.append((u, a))
    return out
def _h(*a): raise TimeoutError()
def work(item):
    u, ref = item; signal.signal(signal.SIGALRM, _h); signal.alarm(120); t = time.time()
    try:
        r = M.decide(M.from_upper(u)); a = r.answer
        if any(x.stats.get('select') == 0 for x in ([y for _, y in r.components] if r.components else [r])):
            print('FALLBACK', list(u), a, r.reason, flush=True)
    except TimeoutError: a = 'TIMEOUT'
    finally: signal.alarm(0)
    return u, ref, a, time.time() - t
if __name__ == '__main__':
    sets = {'rank4_|b|<=5': refs(F + 'e7_n4_R5_all.jsonl', [F + 'e7_n4_R5_nostar_rust.jsonl']),
            'rank5_|b|<=2_sample': refs(F + 'e9_n5_R2.jsonl', [F + 'e8_e9timeouts.jsonl'])}
    for name, items in sets.items():
        bad = unk = tos = 0; tsum = tmax = 0; t0 = time.time()
        with Pool(6) as pool:
            for u, ref, a, dt in pool.imap_unordered(work, items, chunksize=16):
                tsum += dt; tmax = max(tmax, dt)
                if a == 'TIMEOUT': tos += 1; print('TIMEOUT', name, list(u), ref, flush=True)
                elif ref == 'UNKNOWN': unk += 1
                elif ref != a: bad += 1; print('DISAGREE', name, list(u), 'ref', ref, 'auto', a, flush=True)
        print('SUMMARY', name, len(items), 'disagreements', bad, 'auto timeouts(120s)', tos, 'ref unknown', unk, 'tsum %.0f tmax %.1f wall %.0f' % (tsum, tmax, time.time() - t0), flush=True)
