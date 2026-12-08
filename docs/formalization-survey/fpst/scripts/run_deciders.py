#!/usr/bin/env python3
"""Run the project decider mutation_acyclic.py on every quiver of the catalogue (one representative per
isomorphism class up to global reversal), in parallel subprocesses with a time limit.

Writes ../data/deciders.json: for each class: members, answer (YES/NO/TIMEOUT), reason, mutation sequence to an
acyclic quiver and the acyclic quiver reached (YES), seconds.
"""
import json, os, sys, subprocess, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qutil import isomorphism, neg

ROOT = '/home/bepis/math/quiver-mutation'
PY = '/run/current-system/sw/bin/python3'
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def classes(quivers):
    reps = []           # (name, B, [members])
    for name, q in quivers.items():
        B = q['B']
        for r in reps:
            if len(r[1]) == len(B) and (isomorphism(r[1], B) or isomorphism(neg(r[1]), B)):
                r[2].append(name); break
        else:
            reps.append((name, B, [name]))
    return reps


DRIVER = r'''
import sys, json
sys.path.insert(0, %r)
import mutation_acyclic as ma
B = json.loads(sys.argv[1])
r = ma.decide(B)
out = dict(answer=r.answer, reason=r.reason)
c = r.certificate
if c:
    out['acyclic'] = c.get('acyclic'); out['kind'] = c.get('kind')
    if 'path' in c: out['path'] = c['path']
    if 'path_end' in c: out['path_end'] = c['path_end']
if r.components:
    out['components'] = [(comp, rc.answer) for comp, rc in r.components]
print(json.dumps(out, default=str))
''' % ROOT


def run_one(B, limit):
    t0 = time.time()
    try:
        p = subprocess.run([PY, '-c', DRIVER, json.dumps(B)], capture_output=True, text=True, timeout=limit)
        if p.returncode != 0:
            return dict(answer='ERROR', reason=p.stderr[-500:], seconds=time.time() - t0)
        d = json.loads(p.stdout.strip().split('\n')[-1]); d['seconds'] = time.time() - t0
        return d
    except subprocess.TimeoutExpired:
        return dict(answer='TIMEOUT', seconds=time.time() - t0)


def main(limit=1800, workers=48):
    cat = json.load(open(os.path.join(DATA, 'catalogue.json')))
    reps = classes(cat['quivers'])
    print('classes:', len(reps), flush=True)
    res = {}
    with ThreadPoolExecutor(workers) as ex:
        futs = {ex.submit(run_one, B, limit): (name, B, mem) for (name, B, mem) in reps}
        for f in futs:
            name, B, mem = futs[f]
            d = f.result(); d['members'] = mem; d['n'] = len(B); d['B'] = B
            res[name] = d
            print('%-45s n=%-3d %-8s %6.1fs  (%d members)' % (name, len(B), d['answer'], d['seconds'], len(mem)),
                  flush=True)
    json.dump(res, open(os.path.join(DATA, 'deciders.json'), 'w'), indent=0)


if __name__ == '__main__':
    main(*(int(a) for a in sys.argv[1:]))
