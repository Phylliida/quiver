"""Tally the first-found hunt logs ffh/*.log (ff_hunt.py output)."""
import glob, re, ast, collections, os
os.chdir('/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
T = collections.defaultdict(lambda: [0, 0, collections.Counter(), {}, 0])
for f in sorted(glob.glob('ffh/*.log')):
    if 'ratpair' in f or 'dtype' in f: continue
    sus = sum(1 for l in open(f) if l.startswith('SUSPECT'))
    for line in open(f):
        m = re.match(r'(\w+) (\d+) w (\d+) seed (\d+) U tested (\d+) tally (\{.*\}) max steps (\{.*\})', line.strip())
        if not m: continue
        mode, n, w = m.group(1), int(m.group(2)), int(m.group(3))
        key = (mode, n); tl = ast.literal_eval(m.group(6)); ms = ast.literal_eval(m.group(7))
        T[key][0] += int(m.group(5)); T[key][1] += sum(tl.values())
        for k, v in tl.items(): T[key][2][k] += v
        for k, v in ms.items(): T[key][3][k] = max(T[key][3].get(k, 0), v)
        T[key][4] += sus
for k in sorted(T):
    U, R, tl, ms, sus = T[k]
    print(k, 'U', U, 'runs', R, dict(tl), 'max', ms, 'suspect lines', sus)
