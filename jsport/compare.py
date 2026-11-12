# Compare JS results with the Python reference (both in the run_py_auto.py format):
#   python3 compare.py ref/py_SET.jsonl out/js_SET.jsonl [--quiet]
# Reports answer disagreements (the target is 0), reason mismatches, certificate mismatches (kind, order, m, s,
# acyclic, path, end, reflection class), scheduler-stat mismatches, failed path re-checks, and timings.
import sys, json
a = [json.loads(l) for l in open(sys.argv[1])]; b = [json.loads(l) for l in open(sys.argv[2])]
quiet = '--quiet' in sys.argv
b.sort(key=lambda x: x.get('i', 0))
pa = {json.dumps(x['u']): x for x in a}
cnt = dict(cases=0, answer=0, reason=0, cert=0, stats=0, applied=0, py_timeout=0); shown = 0
tpy = tjs = 0.0; mpy = mjs = (0.0, None)
for y in b:
    x = pa[json.dumps(y['u'])]; cnt['cases'] += 1
    if x['answer'] == 'TIMEOUT': cnt['py_timeout'] += 1; continue
    tpy += x['seconds']; tjs += y['seconds']
    if x['seconds'] > mpy[0]: mpy = (x['seconds'], x['u'])
    if y['seconds'] > mjs[0]: mjs = (y['seconds'], y['u'])
    diffs = []
    if x['answer'] != y['answer']: diffs.append('answer')
    if len(x['comps']) != len(y['comps']): diffs.append('ncomps')
    for cx, cy in zip(x['comps'], y['comps']):
        if cx['answer'] != cy['answer'] and 'answer' not in diffs: diffs.append('answer')
        if cx.get('reason') != cy.get('reason'): diffs.append('reason')
        cd = [k for k in ('kind', 'order', 'm', 's', 'acyclic', 'path', 'end') if cx.get(k) != cy.get(k)]
        if cx.get('cls') is not None and cy.get('cls') is not None and cx['cls'] != cy['cls']: cd.append('cls')
        if cd: diffs.append('cert:' + '/'.join(cd))
        if {k: int(v) for k, v in cx.get('stats', {}).items()} != {k: int(v) for k, v in cy.get('stats', {}).items()}: diffs.append('stats')
        if cy.get('applied_ok') is False: diffs.append('applied')
    for d in set(diffs):
        k = d.split(':')[0]
        if k in cnt: cnt[k] += 1
    if diffs and (not quiet or 'answer' in diffs) and shown < 15:
        shown += 1
        print('DIFF', x['u'], diffs)
        for cx, cy in zip(x['comps'], y['comps']):
            if cx.get('reason') != cy.get('reason'): print('   py:', cx.get('reason'), '\n   js:', cy.get('reason'))
            if cx.get('stats') != cy.get('stats'): print('   py stats:', cx.get('stats'), '\n   js stats:', cy.get('stats'))
print('%s: %d cases | answer disagreements %d | reason mismatches %d | certificate mismatches %d | stats mismatches %d | path re-check failures %d | py timeouts %d'
      % (sys.argv[2], cnt['cases'], cnt['answer'], cnt['reason'], cnt['cert'], cnt['stats'], cnt['applied'], cnt['py_timeout']))
print('   time: python %.2f s total (max %.2f s at %s), js %.2f s total (max %.2f s at %s)' % (tpy, mpy[0], mpy[1], tjs, mjs[0], mjs[1]))
