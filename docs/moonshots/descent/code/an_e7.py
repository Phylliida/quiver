import json, sys, collections, statistics, math
recs = [json.loads(l) for l in open(sys.argv[1])]
ok = [r for r in recs if not r.get('skip') and r.get('runs')]
print('records', len(recs), 'measured', len(ok), 'skipped', sum(1 for r in recs if r.get('skip')))
runs = [(r, x) for r in ok for x in r['runs']]
print('kinds greedy', collections.Counter(x['kind'] for r, x in runs), 'acc', collections.Counter(x['acc_kind'] for r, x in runs))
print('same end basis', collections.Counter(x['same'] for r, x in runs))
for kind in ('random', 'mixed'):
    rr = [(r, x) for r, x in runs if r['kind'] == kind]
    print(kind, 'runs', len(rr), 'greedy max %d mean %.1f | acc max %d mean %.1f | acc>greedy: %d' % (
        max(x['steps'] for r, x in rr), statistics.mean(x['steps'] for r, x in rr), max(x['acc_it'] for r, x in rr),
        statistics.mean(x['acc_it'] for r, x in rr), sum(1 for r, x in rr if x['acc_it'] > x['steps'])))
# mixed: by k
byk = collections.defaultdict(list)
for r, x in runs:
    if r['kind'] == 'mixed': byk[r['k']].append((x['steps'], x['acc_it']))
for k in sorted(byk):
    v = byk[k]; print('  mixed k=%3d: greedy max %4d mean %6.1f | acc max %3d mean %5.1f' % (k, max(a for a, b in v), statistics.mean(a for a, b in v), max(b for a, b in v), statistics.mean(b for a, b in v)))
# random: acc iterations vs log10 beta
bb = collections.defaultdict(list)
for r, x in runs:
    if r['kind'] == 'random': bb[min(50, int(r['logbeta']) // 5 * 5)].append((x['steps'], x['acc_it']))
print('random by log10(beta) bucket: (greedy max, acc max, acc mean)', {k: (max(a for a, b in v), max(b for a, b in v), round(statistics.mean(b for a, b in v), 1)) for k, v in sorted(bb.items())})
