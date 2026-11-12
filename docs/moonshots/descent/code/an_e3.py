import json, sys, math, collections, statistics
recs = [json.loads(l) for l in open(sys.argv[1])]
wild = [r for r in recs if r.get('type') == 'wild' and r.get('runs')]
print('records', len(recs), 'wild', len(wild), 'skipped', sum(1 for r in recs if r.get('skip')))
runs = [(r, x) for r in wild for x in r['runs'] if x.get('kind') not in (None, 'zero')]
print('runs', len(runs), 'kinds', collections.Counter(x['kind'] for r, x in runs), 'tri', collections.Counter(x.get('tri') for r, x in runs))
print('m', collections.Counter(x.get('m') for r, x in runs))
print('steps <= ht0-n violations', sum(1 for r, x in runs if x.get('ht0') and x['steps'] > x['ht0'] - r['n']))
# by n
for n in range(3, 7):
    v = [x['steps'] for r, x in runs if r['n'] == n]
    if v: print('n=%d runs=%d max=%d mean=%.1f median=%d' % (n, len(v), max(v), statistics.mean(v), statistics.median(v)))
# by L (max over s) and min over s
byL = collections.defaultdict(list)
for r in wild:
    st = [x['steps'] for x in r['runs'] if 'steps' in x]
    if st: byL[r['L']].append((max(st), min(st), r['beta']))
print('L: n  max(max_s) mean(max_s) mean(min_s) median log10 beta')
for L in sorted(byL):
    v = byL[L]
    print('%2d: %3d %4d %6.1f %6.1f %6.1f' % (L, len(v), max(a for a, b, c in v), statistics.mean(a for a, b, c in v),
          statistics.mean(b for a, b, c in v), statistics.median(math.log10(c) for a, b, c in v)))
# steps vs ell (axis offset)
print('steps - ell: ', collections.Counter(min(9, max(-9, (x['steps'] - x['ell']) // 5 * 5)) for r, x in runs if x.get('ell') is not None))
# relation steps <= L*? + ell
viol = [(r['n'], r['L'], x['ell'], x['steps']) for r, x in runs if x.get('ell') is not None and x['steps'] > r['L'] * 3 + x['ell']]
print('steps > 3L + ell:', len(viol), viol[:10])
cor = [(x['steps'], r['L'] + x['ell']) for r, x in runs if x.get('ell') is not None]
print('max steps/(L+ell+1) = %.2f' % max(a / (b + 1) for a, b in cor))
# steps vs log10 beta bucket
bb = collections.defaultdict(list)
for r, x in runs: bb[min(12, int(math.log10(r['beta'] + 1)))].append(x['steps'])
print('log10 beta bucket: max steps, mean', {k: (max(v), round(statistics.mean(v), 1)) for k, v in sorted(bb.items())})
