import json, sys, math, collections
recs = [json.loads(l) for l in open(sys.argv[1])]
wild = [r for r in recs if r.get('type') == 'wild' and r.get('runs')]
print('records', len(recs), 'wild', len(wild))
bad = [(r['seed'], x['kind'], x.get('tri')) for r in wild for x in r['runs'] if x.get('kind') not in ('obtuse', 'zero') or (x.get('kind') == 'obtuse' and not x.get('tri'))]
print('non-obtuse or non-tri runs:', len(bad), bad[:5])
ms = collections.Counter(x.get('m') for r in wild for x in r['runs'] if x.get('kind') == 'obtuse')
print('certificate m (window 3):', ms)
# steps vs L
byL = collections.defaultdict(list)
for r in wild:
    st = [x['steps'] for x in r['runs'] if 'steps' in x]
    byL[r['L']].append((max(st), min(st), r['n'], r['beta'], r['maxC']))
print('L : count  max(maxsteps)  mean(maxsteps)  mean(minsteps)  max beta  max maxC')
for L in sorted(byL):
    v = byL[L]
    print('%2d : %3d  %4d  %6.1f  %6.1f  %8d  %8d' % (L, len(v), max(x[0] for x in v), sum(x[0] for x in v)/len(v),
          sum(x[1] for x in v)/len(v), max(x[3] for x in v), max(x[4] for x in v)))
# ratio steps / (L + n)
worst = sorted(wild, key=lambda r: -max(x['steps'] for x in r['runs'] if 'steps' in x))[:12]
print('worst instances:')
for r in worst:
    st = [x['steps'] for x in r['runs'] if 'steps' in x]
    print(' n=%d W=%d L=%d beta=%d maxC=%d rho=%.3f steps=%s alphas=%s' % (r['n'], r['W'], r['L'], r['beta'], r['maxC'], r['rho'], st,
          [x['alphas'] for x in r['runs'] if 'steps' in x][st.index(max(st))]))
# steps - L
d = [max(x['steps'] for x in r['runs'] if 'steps' in x) - r['L'] for r in wild]
print('max(steps) - L : max %d, distribution %s' % (max(d), sorted(collections.Counter(d).items())))
# test H: steps <= sum over c-vectors (ht - 1) where ht0 = sum |C0| (relative to final slice)
viol = [(r['seed'], x['steps'], x['ht0'] - r['n']) for r in wild for x in r['runs'] if x.get('ht0') is not None and x['steps'] > x['ht0'] - r['n']]
print('H_ht (steps <= ht0 - n) violations:', len(viol), 'of', sum(1 for r in wild for x in r['runs'] if x.get('ht0') is not None), viol[:8])
