# compare py / js / rs / wasm results in a per-case directory (cN.jsonl, cN.<eng>.out, cN.<eng>.time)
import sys, json, glob, re, os
d = sys.argv[1]; engines = ['py', 'js', 'jsl', 'rs2', 'msl', 'wasm2', 'wasm3']
files = sorted(glob.glob(d + '/c*.jsonl'), key=lambda f: int(re.findall(r'c(\d+)\.jsonl', f)[0]))
def rd(b, e):
    try:
        rc, ms = open(b + '.' + e + '.time').read().split(); rc = int(rc)
        o = json.loads(open(b + '.' + e + '.out').read()) if rc == 0 else None
        return rc, int(ms) / 1000, o
    except Exception: return None, None, None
def key(o):
    return (o['answer'], [(c['answer'], c['reason'], c.get('path'), c.get('end'), c.get('cls'), c.get('acyclic'), c.get('m'), c.get('s')) for c in o['comps']])
dis = 0; rows = []
for f in files:
    b = f[:-6]; u = json.loads(open(f).read()); res = {e: rd(b, e) for e in engines}
    done = {e: r[2] for e, r in res.items() if r[2] is not None}
    keys = {e: key(o) for e, o in done.items()}
    agree = len(set(json.dumps(k) for k in keys.values())) <= 1
    if not agree: dis += 1
    for e, o in done.items():
        for c in o['comps']:
            if c['answer'] == 'YES' and c.get('applied_ok') is False: agree = False
    ans = next(iter(done.values()))['answer'] if done else '???'
    cells = []
    for e in engines:
        rc, t, o = res[e]
        cells.append('%-9s' % ('-' if rc is None else ('%.2fs' % t if rc == 0 else 'TO>%ds' % round(t))))
    rows.append('%-38s %-3s %s %s' % (u, ans, ' '.join(cells), 'ok' if agree else 'DISAGREE'))
print('%-38s %-3s %s' % ('case', 'ans', ' '.join('%-9s' % e for e in engines)))
print('\n'.join(rows)); print('%s: %d cases, %d disagreements' % (d, len(files), dis))
