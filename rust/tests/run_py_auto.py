# Reference runs of mutation_acyclic.py in the test-driver format of run_py.py / `mutation-acyclic --batch`, plus the
# scheduler stats and a per-case timeout:   python3 run_py_auto.py CASES [ORDERS=auto] [TIMEOUT_PER_CASE]
# Test knobs (same as the Rust binary's): MA_AUTO_SKIP=vortex,sub3,comb skips those early steps of orders='auto'
# (adding 'select' skips SELECT, so the class search runs); MA_AUTO_LATE=N runs the late filters after N instead of
# 4000 descent steps. (Monkeypatching only; the reference
# file is not modified.) Compare with:  python3 cmp_full.py py.jsonl rs.jsonl
import sys, json, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from mutation_acyclic import *
import os, mutation_acyclic as _M
_skip = os.environ.get('MA_AUTO_SKIP', '').split(',')
if 'comb' in _skip: _M.combinatorial_yes = lambda B, budget=400: None
if 'vortex' in _skip: _M.vortex_filter = lambda B: None
if 'select' in _skip: _M._select = lambda *a, **k: None
if os.environ.get('MA_AUTO_LATE'): _M._decide_auto.__defaults__ = (32, int(os.environ['MA_AUTO_LATE']))
if 'sub3' in _skip:
    _sqf = _M.subquiver_filter
    _M.subquiver_filter = lambda B, sizes=(3,): None if tuple(sizes) == (3,) else _sqf(B, sizes)
def comp_info(B, comp, r):
    c = r.certificate; d = dict(vertices=comp, answer=r.answer, reason=r.reason)
    if c:
        d['kind'] = c['kind']
        if c['kind'] == 'acyclic-input': path, end = [], c['acyclic']
        elif c['kind'] == 'mutation-path': path, end = c['path'], c['acyclic']
        else: path, end = c['path'], c['path_end']; d['acyclic'] = [list(map(int, r_)) for r_ in c['acyclic']]; d['order'] = list(c['order']); d['m'] = c['m']; d['s'] = c['s']
        d['path'] = list(path); d['end'] = upper(end); d['cls'] = list(reflection_class(end)) if len(end) <= 7 else None
    d['stats'] = r.stats
    return d
class TO(Exception): pass
def alarm(*a): raise TO()
signal.signal(signal.SIGALRM, alarm)
orders = sys.argv[2] if len(sys.argv) > 2 else 'auto'; tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 0
for line in open(sys.argv[1]):
    q = json.loads(line); B = from_upper(tuple(q)); t = time.time()
    try:
        signal.alarm(tmo); r = decide(B, orders=orders); signal.alarm(0)
    except TO:
        print(json.dumps(dict(u=q, answer='TIMEOUT', comps=[], seconds=round(time.time() - t, 4))), flush=True); continue
    dt = time.time() - t
    comps = [comp_info(B, comp, rc) for comp, rc in r.components] if r.components else [comp_info(B, list(range(len(B))), r)]
    print(json.dumps(dict(u=q, answer=r.answer, comps=comps, seconds=round(dt, 4))), flush=True)
