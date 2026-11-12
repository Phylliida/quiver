import sys, json, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from mutation_acyclic import *
def comp_info(B, comp, r):
    c = r.certificate; d = dict(vertices=comp, answer=r.answer, reason=r.reason)
    if c:
        d['kind'] = c['kind']
        if c['kind'] == 'acyclic-input': path, end = [], c['acyclic']
        elif c['kind'] == 'mutation-path': path, end = c['path'], c['acyclic']
        else: path, end = c['path'], c['path_end']; d['acyclic'] = [list(map(int, r_)) for r_ in c['acyclic']]; d['order'] = list(c['order']); d['m'] = c['m']; d['s'] = c['s']
        d['path'] = list(path); d['end'] = upper(end); d['cls'] = list(reflection_class(end))
    return d
for line in open(sys.argv[1]):
    q = json.loads(line); B = from_upper(tuple(q)); t = time.time()
    r = decide(B); dt = time.time() - t
    comps = [comp_info(B, comp, rc) for comp, rc in r.components] if r.components else [comp_info(B, list(range(len(B))), r)]
    print(json.dumps(dict(u=q, answer=r.answer, comps=comps, seconds=round(dt, 4))), flush=True)
