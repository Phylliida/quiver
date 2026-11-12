# strict comparison of two run_py-format files (python3 cmp_full.py A.jsonl B.jsonl): answer, reason, kind, path, end,
# acyclic, m, s, scheduler stats (when both have them), reflection class (when both have it; drivers skip it for n > 8)
import sys, json
a = [json.loads(l) for l in open(sys.argv[1])]; b = [json.loads(l) for l in open(sys.argv[2])]
assert len(a) == len(b)
bad = 0; nstats = 0
for x, y in zip(a, b):
    assert x['u'] == y['u']
    diffs = []
    if x['answer'] != y['answer']: diffs.append('answer')
    for cx, cy in zip(x['comps'], y['comps']):
        for k in ('vertices', 'answer', 'reason', 'kind', 'path', 'end', 'acyclic', 'm', 's'):
            if cx.get(k) != cy.get(k): diffs.append(k)
        if cx.get('cls') is not None and cy.get('cls') is not None and cx['cls'] != cy['cls']: diffs.append('cls')
        if 'stats' in cx and 'stats' in cy:
            nstats += 1
            sx = {k: int(v) for k, v in cx['stats'].items()}; sy = {k: int(v) for k, v in cy['stats'].items()}
            if sx != sy: diffs.append('stats')
    if len(x['comps']) != len(y['comps']): diffs.append('ncomps')
    if diffs: bad += 1; print('DIFF', x['u'], diffs) if bad <= 10 else None
print('%s vs %s: %d cases, %d with any difference (stats compared on %d components)' % (sys.argv[1], sys.argv[2], len(a), bad, nstats))
