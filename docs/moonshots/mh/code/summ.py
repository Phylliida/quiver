import json, sys
from collections import Counter
for fn in sys.argv[1:]:
    c = Counter(); e = Counter(); tight = 0; tot = 0; cap = 0; s2 = 0; Dmax = 0; bad = []
    for l in open(fn):
        d = json.loads(l)
        if d.get('cap'):
            cap += 1; continue
        tot += 1
        c[d['ngood']] += 1
        e[d['ent']] += 1
        s2 += d['S2']
        Dmax = max(Dmax, d['D'])
        allok = all(m <= d['M'] for m in d['goodM'])
        tight += allok
        if not allok:
            bad.append(d)
    print(fn, 'n', tot, 'cap', cap, 'S2', s2, 'allgood<=', tight, 'Dmax', Dmax, 'ngood', sorted(c.items()), 'ent', dict(e))
    for d in bad[:5]:
        print('  ALLGOOD-FAIL', d['u'], 'M', d['M'], 'D', d['D'], 'goodM', d['goodM'], 'goodk', d['goodk'])
