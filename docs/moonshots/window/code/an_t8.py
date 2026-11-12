import json, sys
from collections import Counter
for f in sys.argv[1:]:
    c = Counter(); mx = []; secs = []; opens = []
    for l in open(f):
        r = json.loads(l)
        if r.get('err'): c['err'] += 1; continue
        dw = r.get('dw', ['?'])[0]
        if dw == 'YES': c['YES'] += 1; secs.append(r.get('sec', 0)); continue
        c['caps:' + str(r.get('caps'))] += 1
        caps = [row[1] for cl in r.get('classes', []) for row in cl['rows'] if isinstance(row[1], int)]
        if caps: mx.append(max(caps))
        secs.append(r.get('sec', 0))
        if r.get('caps') != 'NO-rule': opens.append(r['u'])
        for cl in r.get('classes', []):
            for row in cl['rows']: c['out:' + row[2]] += 1
    mx.sort(); secs.sort()
    print(f.split('/')[-1], dict(c))
    if mx: print('  per-input max cap: median %d  p90 %d  max %d' % (mx[len(mx)//2], mx[int(0.9*(len(mx)-1))], mx[-1]))
    if secs: print('  sec per input: median %.2f max %.2f' % (secs[len(secs)//2], secs[-1]))
    if opens: print('  OPEN:', opens[:10])
