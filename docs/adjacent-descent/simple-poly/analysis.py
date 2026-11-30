"""Tables and fits from data/res_*.jsonl -> data/analysis.md (markdown fragments used in REPORT.md)."""
import json, math, collections, sys, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
FILES = ['res_fam1.jsonl', 'res_fam2.jsonl', 'res_fam3s.jsonl', 'res_fam3b.jsonl', 'res_fam5.jsonl', 'res_fam4.jsonl']
MODES = ['0+1', 'a+1', 'ab+1', 'ab-1']


def load():
    rows = []
    for f in FILES:
        p = os.path.join(D, f)
        if not os.path.exists(p): continue
        for l in open(p):
            d = json.loads(l); d['file'] = f; rows.append(d)
    return rows


def truth(d):
    if d.get('truth') in ('YES', 'NO'): return d['truth']
    if d.get('decide') in ('YES', 'NO'): return d['decide']
    return None


def answer(d, key):
    lam = d.get('lam')
    if lam is None: return 'ERR'
    if lam != 'pass':
        if lam in ('fail', 'zero', 'notinclass', 'nolambda'): return 'NO'
        return 'NA'                                  # non-wild Coxeter at the Lambda order
    r = d['runs'].get(key)
    if r is None: return 'ERR'
    return {'YES': 'YES', 'STUCK': 'NO', 'ZERO': 'NO', 'CAP': 'CAP'}.get(r['out'], 'ERR')


def fit(pts):
    """least squares log y = log C + p log x; returns (C, p, n)."""
    pts = [(x, y) for x, y in pts if x > 0 and y > 0]
    if len(pts) < 3: return None
    lx = [math.log(x) for x, _ in pts]; ly = [math.log(y) for _, y in pts]
    mx = sum(lx) / len(lx); my = sum(ly) / len(ly)
    sxx = sum((a - mx) ** 2 for a in lx)
    if sxx == 0: return None
    p = sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sxx
    return math.exp(my - p * mx), p, len(pts)


def fam_of(d):
    f = d['family']
    return f


def main():
    rows = load(); out = []
    errs = [d for d in rows if 'error' in d]
    fams = collections.OrderedDict()
    for d in rows:
        if 'error' in d: continue
        fams.setdefault(fam_of(d), []).append(d)
    out.append('## Instance counts\n')
    out.append('| family | instances | n | X range | truth YES/NO/unknown | decide finished (60 s) |')
    out.append('|---|---|---|---|---|---|')
    for f, L in fams.items():
        ns = sorted(set(d['n'] for d in L)); xs = [d['X'] for d in L]
        t = collections.Counter(truth(d) for d in L)
        dec = sum(1 for d in L if d.get('decide') in ('YES', 'NO'))
        out.append('| %s | %d | %s | %d..%d | %d/%d/%d | %d |' % (f, len(L), ','.join(map(str, ns)), min(xs), max(xs),
                                                                t['YES'], t['NO'], t[None], dec))
    if errs: out.append('\nworker errors: %d (%s)\n' % (len(errs), ', '.join(e['id'] for e in errs[:10])))
    # outcomes
    out.append('\n## Outcomes of the two-test procedure (per descent mode)\n')
    out.append('| family | mode | YES | NO(lam) | NO(stuck/zero) | CAP | NA (non-wild) | mismatches vs truth |')
    out.append('|---|---|---|---|---|---|---|---|')
    mism = []
    for f, L in fams.items():
        for key in MODES:
            c = collections.Counter(); mm = 0
            for d in L:
                a = answer(d, key); t = truth(d)
                if a == 'NO' and d.get('lam') != 'pass': c['NOlam'] += 1
                else: c[a] += 1
                aa = 'NO' if a in ('NO', 'CAP') else a
                if t is not None and aa in ('YES', 'NO') and aa != t:
                    mm += 1; mism.append((f, key, d['id'], t, a, d.get('lam'), d['runs'].get(key, {}).get('out')))
            out.append('| %s | %s | %d | %d | %d | %d | %d | %d |' % (f, key, c['YES'], c['NOlam'], c['NO'], c['CAP'], c['NA'], mm))
    out.append('\n### Mismatches (two-test answer vs truth; CAP counted as NO)\n')
    prim = [m for m in mism if m[1] != 'ab-1']
    capm = collections.Counter((m[0], m[1]) for m in prim if m[4] == 'CAP')
    real = [m for m in prim if m[4] != 'CAP']
    out.append('rel=+1 modes: %d mismatches, of which %d are baseline CAPs (%s) and %d are wrong answers; '
               'rel=-1 (ab-1): %d mismatches (all YES instances answered STUCK/NO).\n' % (
                   len(prim), sum(capm.values()), ', '.join('%s %s: %d' % (a, b, c) for (a, b), c in sorted(capm.items())),
                   len(real), len(mism) - len(prim)))
    for m in real: out.append('* %s %s `%s`: truth %s, answer %s (lam %s, descent %s)' % m)
    # growth
    out.append('\n## Macro-steps and time against X (rel=+1, runs with outcome YES or STUCK)\n')
    out.append('| family | mode | runs | max macros | median macros | fit macros ~ C X^p (C, p) | max s | fit time ~ X^p (p) | CAP |')
    out.append('|---|---|---|---|---|---|---|---|---|')
    for f, L in fams.items():
        for key in ['0+1', 'a+1', 'ab+1', 'U0+1', 'Ua+1', 'Uab+1']:
            pts = []; tp = []; caps = 0
            for d in L:
                r = d['runs'].get(key)
                if not r or r.get('out') == 'ERROR': continue
                if r['out'] == 'CAP': caps += 1; continue
                pts.append((d.get('XU', d['X']), r['macros'])); tp.append((d.get('XU', d['X']), max(r['seconds'], 1e-4)))
            if not pts and not caps: continue
            ms = sorted(y for _, y in pts)
            F = fit(pts); Ft = fit(tp)
            out.append('| %s | %s | %d | %s | %s | %s | %s | %s | %d |' % (
                f, key, len(pts), ms[-1] if ms else '-', ms[len(ms) // 2] if ms else '-',
                ('%.3g, %.2f' % (F[0], F[1])) if F else '-', ('%.3f' % max(y for _, y in tp)) if tp else '-',
                ('%.2f' % Ft[1]) if Ft else '-', caps))
    # X buckets
    out.append('\n## Macro-steps by X bucket (rel=+1; median/max over finished runs; plain = plain-move count of the a+1 run)\n')
    bks = [(1, 8), (8, 32), (32, 128), (128, 512), (512, 5000)]
    out.append('| family | X bucket | runs | mode 0 med/max (CAP) | mode a med/max | mode ab med/max | built order Ua med/max | plain med/max |')
    out.append('|---|---|---|---|---|---|---|---|')
    def mm(v):
        v = sorted(v)
        return ('%d/%d' % (v[len(v) // 2], v[-1])) if v else '-'
    for f, L in fams.items():
        for lo, hi in bks:
            Ls = [d for d in L if lo <= d.get('XU', d['X']) < hi]
            if not Ls: continue
            col = {}
            for key in ('0+1', 'a+1', 'ab+1', 'Ua+1'):
                col[key] = [d['runs'][key]['macros'] for d in Ls if key in d['runs'] and d['runs'][key].get('out') in ('YES', 'STUCK', 'ZERO')]
            cap0 = sum(1 for d in Ls if d['runs'].get('0+1', {}).get('out') == 'CAP')
            plain = [d['runs']['a+1']['plain'] for d in Ls if 'a+1' in d['runs'] and d['runs']['a+1'].get('out') in ('YES', 'STUCK', 'ZERO')]
            out.append('| %s | [%d,%d) | %d | %s (%d) | %s | %s | %s | %s |' % (f, lo, hi, len(Ls), mm(col['0+1']), cap0, mm(col['a+1']),
                                                                       mm(col['ab+1']), mm(col['Ua+1']), mm(plain)))
    # plain-move growth
    out.append('\n## Plain-move counts (what the accelerated runs stand for)\n')
    out.append('| family | runs | max plain moves | fit plain ~ C X^p (C, p) | fit log2(plain) ~ a X (a) |')
    out.append('|---|---|---|---|---|')
    for f, L in fams.items():
        pts = []
        for d in L:
            r = d['runs'].get('ab+1') or d['runs'].get('a+1')
            if r and r.get('out') in ('YES', 'STUCK', 'ZERO'): pts.append((d.get('XU', d['X']), r['plain']))
        if len(pts) < 3: continue
        F = fit(pts)
        lin = [(x, math.log2(max(y, 1))) for x, y in pts]
        a = sum(x * y for x, y in lin) / max(1, sum(x * x for x, _ in lin))
        out.append('| %s | %d | %d | %s | %.3f |' % (f, len(pts), max(y for _, y in pts), ('%.3g, %.2f' % (F[0], F[1])) if F else '-', a))
    # accelerations firing
    out.append('\n## How often the accelerations fire (rel=+1)\n')
    out.append('| family | mode | runs | runs with Euclid | Euclid macros | moves in Euclid runs | runs with FF | FF macros | FF block kinds (L) |')
    out.append('|---|---|---|---|---|---|---|---|---|')
    for f, L in fams.items():
        for key in ['a+1', 'ab+1', 'Ua+1', 'Uab+1']:
            rs = [d['runs'][key] for d in L if key in d.get('runs', {}) and d['runs'][key].get('out') != 'ERROR']
            if not rs: continue
            kinds = collections.Counter()
            for r in rs:
                for g in r.get('ff_log', []): kinds['%s(L=%d)' % (g['kind'], g['L'])] += 1
            out.append('| %s | %s | %d | %d | %d | %d | %d | %d | %s |' % (
                f, key, len(rs), sum(1 for r in rs if r['euclid']), sum(r['euclid'] for r in rs),
                sum(r['euclid_moves'] for r in rs), sum(1 for r in rs if r['ff']), sum(r['ff'] for r in rs),
                ', '.join('%s x%d' % kv for kv in kinds.most_common(6)) or '-'))
    # end-state agreement
    out.append('\n## End-state agreement with the baseline (runner data, rel=+1)\n')
    agree = collections.Counter()
    for d in rows:
        if 'error' in d: continue
        for k0, keys in (('0+1', ('a+1', 'ab+1')), ('U0+1', ('Ua+1', 'Uab+1'))):
          r0 = d['runs'].get(k0)
          if not r0 or r0['out'] in ('CAP', 'ERROR'): continue
          for key in keys:
            r = d['runs'].get(key)
            if not r: continue
            same = (r['out'], r['W'], r['plain']) == (r0['out'], r0['W'], r0['plain'])
            agree[(key, same)] += 1
            if not same: out.append('* DIFF %s %s: %s/%s plain %s/%s' % (d['id'], key, r['out'], r0['out'], r['plain'], r0['plain']))
    out.append('; '.join('%s: %d identical, %d different' % (k, agree[(k, True)], agree[(k, False)])
                         for k in ('a+1', 'ab+1', 'Ua+1', 'Uab+1')) + ' (outcome, final W, plain-move count).')
    # criterion check at built orders
    out.append('\n## Built orders (families braidbuilt, multistretch): descent at U\' vs lam+ test at that order\n')
    cc = collections.Counter(); crit = []
    for d in rows:
        if 'error' in d or 'lamU' not in d: continue
        t = truth(d); ua = d['runs'].get('Ua+1', {}).get('out')
        cc[(t, d['lamU'], ua)] += 1
        if t == 'NO' and d['lamU'] == 'pass' and ua == 'YES': crit.append(d['id'])
    out.append('| truth (decide) | lam+ at U\' | descent at U\' (mode a) | count |')
    out.append('|---|---|---|---|')
    for k, v in sorted(cc.items(), key=lambda kv: str(kv[0])): out.append('| %s | %s | %s | %d |' % (k + (v,)))
    out.append('\nCRITERION FAILURES at built orders (NO quiver, lam+ passes at U\', acyclic form reached): %d %s' % (len(crit), crit[:20]))
    # flags
    fl = collections.Counter()
    for d in rows:
        for k, r in d.get('runs', {}).items():
            for a, b in r.get('flags', {}).items():
                if a != 'maxdps': fl[a] += b
            fl['maxdps_max'] = max(fl['maxdps_max'], r.get('flags', {}).get('maxdps', 0))
    out.append('\nflag totals over all runs: %s' % dict(fl))
    # NO instances detail
    out.append('\n## NO instances: how they are rejected (rel=+1, mode ab)\n')
    out.append('| family | lam fail | nolambda | non-wild (unit/none) | lam pass, STUCK | ZERO | CAP | STUCK after macros (min/median/max) |')
    out.append('|---|---|---|---|---|---|---|---|')
    for f, L in fams.items():
        Ls = [d for d in L if truth(d) == 'NO']
        if not Ls: continue
        c = collections.Counter(); st = []
        for d in Ls:
            lam = d.get('lam')
            if lam in ('fail', 'zero', 'notinclass'): c['fail'] += 1
            elif lam == 'nolambda': c['nolam'] += 1
            elif lam != 'pass': c['nonwild'] += 1
            else:
                o = d['runs']['ab+1']['out']; c[o] += 1
                if o == 'STUCK': st.append(d['runs']['ab+1']['macros'])
        st.sort()
        out.append('| %s | %d | %d | %d | %d | %d | %d | %s |' % (f, c['fail'], c['nolam'], c['nonwild'], c['STUCK'], c['ZERO'], c['CAP'],
                                                         ('%d/%d/%d' % (st[0], st[len(st) // 2], st[-1])) if st else '-'))
    # decide timing
    out.append('\n## Reference decider time (s) against X\n')
    out.append('| family | finished | TIMEOUT (60 s) | max s finished | fit time ~ X^p (p) |')
    out.append('|---|---|---|---|---|')
    for f, L in fams.items():
        fin = [(d['X'], max(d['decide_s'], 1e-3)) for d in L if d.get('decide') in ('YES', 'NO')]
        to = sum(1 for d in L if d.get('decide') == 'TIMEOUT')
        F = fit(fin)
        out.append('| %s | %d | %d | %s | %s |' % (f, len(fin), to, ('%.1f' % max(y for _, y in fin)) if fin else '-', ('%.2f' % F[1]) if F else '-'))
    open(os.path.join(D, 'analysis.md'), 'w').write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
