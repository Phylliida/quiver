import json, sys
from collections import defaultdict
rows_all = []; viol = 0; worst = -99; tot = 0
byL = defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        r = json.loads(l)
        if r.get('skip'): continue
        tot += 1; viol += r['viol']; worst = max(worst, r['worst'])
        for row in r['rows']:
            if not row: continue
            rows_all.append(row); byL[r['L']].append(row)
def q(v, p): v = sorted(v); return v[int(p * (len(v) - 1))]
print('inputs', tot, 'depth-lemma violations', viol, 'max (dp - n|x-x_k|) over transjective', round(worst, 3))
for key in ('capH_prov', 'cap3_prov', 'capH_true', 'cap3_true'):
    rat = [row[key] / max(row['steps'], 1) for row in rows_all if row.get(key) is not None]
    print('%-10s cap/steps: median %.3g p90 %.3g max %.3g' % (key, q(rat, .5), q(rat, .9), max(rat)))
print('by L (median, max of capH_prov | cap3_prov | steps):')
for L in sorted(byL):
    a = [row['capH_prov'] for row in byL[L] if row.get('capH_prov') is not None]
    b = [row['cap3_prov'] for row in byL[L] if row.get('cap3_prov') is not None]
    s = [row['steps'] for row in byL[L]]
    if a: print('  L=%2d  capH %.3g / %.3g   cap3 %.3g / %.3g   steps %d / %d' % (L, q(a, .5), max(a), q(b, .5), max(b), q(s, .5), max(s)))
