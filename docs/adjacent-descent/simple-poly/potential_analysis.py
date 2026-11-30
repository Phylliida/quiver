"""Potential study analysis: data/pot_fam*.jsonl -> data/potential.md.
Potentials (all as log10, so a "ratio" is 10^(difference)):
  P1 = sum h, P2 = max h, P3 = prod h, P4f = prod h_a^(n-a+1) (weights decreasing in position),
  P4r = prod h_a^a (increasing), P5 = sum_{a<b} |G_ab|, P6 = max |G_ab|, P7 = prod |w_a|_inf, P8 = sum h_a #{b>a: G_ab != 0},
  P9 = sum h_a^2."""
import json, glob, os, math, collections, sys
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
NAMES = ['P1', 'P2', 'P3', 'P4f', 'P4r', 'P4f*', 'P4f_', 'P5', 'P6', 'P7', 'P8', 'P9']
HEIGHT_NAMES = ['P1', 'P2', 'P3', 'P4f', 'P4r', 'P4f*', 'P4f_', 'P8', 'P9']


def ext_best(lh, gm, n, sign):
    """max (sign=+1) or min (sign=-1) of sum_pos (n-pos) log h over the linear extensions of the precedence poset
    (transitive closure of G_ij != 0, i<j): orthogonal neighbours commute, so this is wiggle-invariant. DP on subsets."""
    pred = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if gm >> (i * n + j) & 1: pred[j] |= 1 << i
    for j in range(n):                         # transitive closure
        for i in range(j):
            if pred[j] >> i & 1: pred[j] |= pred[i]
    dp = {0: 0.0}
    for S in sorted(range(1 << n), key=lambda m: bin(m).count('1')):
        if S not in dp: continue
        k = bin(S).count('1')
        for x in range(n):
            if not (S >> x & 1) and (pred[x] & S) == pred[x]:
                v = dp[S] + (n - k) * lh[x]; T = S | (1 << x)
                if T not in dp or (v - dp[T]) * sign > 0: dp[T] = v
    return dp[(1 << n) - 1]


def pots(rec, n):
    lh = rec[5]
    p9 = max(lh) * 2 + math.log10(sum(10 ** (2 * (x - max(lh))) for x in lh))
    gm = rec[12] if len(rec) > 12 else None
    e1 = ext_best(lh, gm, n, 1) if gm is not None else None; e2 = ext_best(lh, gm, n, -1) if gm is not None else None
    return {'P4f*': e1, 'P4f_': e2, 'P1': rec[9], 'P2': rec[10], 'P3': sum(lh), 'P4f': sum((n - a) * x for a, x in enumerate(lh)),
                'P4r': sum((a + 1) * x for a, x in enumerate(lh)), 'P5': rec[6], 'P6': rec[7], 'P7': rec[8], 'P8': rec[11], 'P9': p9}


def load(rule='base', modes=('a', 'ab')):
    runs = []
    for f in sorted(glob.glob(os.path.join(D, 'pot_fam*.jsonl'))):
        for l in open(f):
            d = json.loads(l)
            if 'error' in d: continue
            for r in d['runs']:
                if r['rule'] != rule or r['mode'] not in modes or r['out'] == 'ERROR': continue
                r = dict(r); r.update(id=d['id'], family=d['family'], n=d['n'], X=d['X'], truth=d['truth'])
                r['P'] = [pots(x, d['n']) for x in r['pot']]
                runs.append(r)
    return runs


def cls(rec):
    t, dr = rec[0], rec[1]
    return t if t in ('ff', 'euclid') else '%s-%s' % (t, dr)


def fmt(x): return '-' if x is None else ('%.3g' % (10 ** x) if x < 6 else '1e%d' % round(x))


def main():
    out = []
    runs = load()
    yes = [r for r in runs if r['truth'] == 'YES' and r['out'] == 'YES']
    out.append('# Potential study (base rule, modes a and ab, rel=+1)\n')
    out.append('runs: %d (YES endpoints: %d); macro-steps: %d\n' % (len(runs), len(yes), sum(len(r['pot']) - 1 for r in runs)))
    # one-step ratios per class
    st = collections.defaultdict(lambda: collections.defaultdict(list))
    cnt = collections.Counter()
    for r in runs:
        P = r['P']
        for i in range(1, len(P)):
            c = cls(r['pot'][i]); cnt[c] += 1
            for nm in NAMES:
                a, b = P[i - 1][nm], P[i][nm]
                if a is None or b is None: continue
                st[nm][c].append(b - a)
    classes = sorted(cnt)
    out.append('## Worst one-step ratio P_after/P_before by move class (fraction of steps with ratio >= 1 in brackets)\n')
    out.append('classes: ' + ', '.join('%s (%d steps)' % (c, cnt[c]) for c in classes) + '\n')
    out.append('| potential | ' + ' | '.join(classes) + ' |')
    out.append('|---|' + '---|' * len(classes))
    for nm in NAMES:
        row = []
        for c in classes:
            v = st[nm][c]
            row.append('%s [%.2f]' % (fmt(max(v)), sum(1 for x in v if x >= 0) / len(v)) if v else '-')
        out.append('| %s | %s |' % (nm, ' | '.join(row)))
    # windows
    out.append('\n## Worst ratio over windows of w consecutive macro-steps (all classes)\n')
    out.append('| potential | w=1 | w=2 | w=3 | w=n | w=2n | fraction of 1-steps with ratio >= 1 |')
    out.append('|---|---|---|---|---|---|---|')
    for nm in NAMES:
        worst = {}; ge = tot = 0
        for w in (1, 2, 3, 'n', '2n'):
            m = None
            for r in runs:
                ww = r['n'] if w == 'n' else (2 * r['n'] if w == '2n' else w)
                vals = [p[nm] for p in r['P']]
                for i in range(len(vals) - ww):
                    if vals[i] is None or vals[i + ww] is None: continue
                    dlt = vals[i + ww] - vals[i]
                    m = dlt if m is None or dlt > m else m
                    if w == 1: tot += 1; ge += dlt >= 0
            worst[w] = m
        out.append('| %s | %s | %s | %s | %s | %s | %.3f |' % (nm, fmt(worst[1]), fmt(worst[2]), fmt(worst[3]), fmt(worst['n']), fmt(worst['2n']), ge / max(tot, 1)))
    # P4f split by direction and |g|
    out.append('\n## P4f (weights n..1) and P4r (weights 1..n): one-step change by class (log10 ratio: max / median / min)\n')
    out.append('| class | steps | P4f max | P4f median | P4f min | P4r max | P4r median | frac P4f >= 0 |')
    out.append('|---|---|---|---|---|---|---|---|')
    for c in classes:
        v = sorted(st['P4f'][c]); w = sorted(st['P4r'][c])
        if not v: continue
        out.append('| %s | %d | %+.3f | %+.3f | %+.3f | %+.3f | %+.3f | %.3f |' % (c, len(v), v[-1], v[len(v) // 2], v[0], w[-1], w[len(w) // 2], sum(1 for x in v if x >= 0) / len(v)))
    # forward |g|>=2 check against log10(3/2)
    fw = [x for c in classes if c in ('hyp-fwd', 'aff1-fwd') for x in st['P4f'][c]]
    eu = st['P4f']['euclid']
    out.append('\nforward |g|>=2 single moves: worst P4f change %+.4f (claim: <= -log10(3/2) = -0.1761); Euclid macros: worst %+.4f.'
               % (max(fw) if fw else float('nan'), max(eu) if eu else float('nan')))
    # wiggle effect
    wg = collections.defaultdict(list)
    for r in runs:
        for i in range(1, len(r['P'])):
            rec = r['pot'][i]
            if rec[0] in ('hyp', 'aff1', 'fin', 'euclid') and rec[1] == 'fwd' and rec[3] >= 2:
                wg[rec[2]].append(r['P'][i]['P4f'] - r['P'][i - 1]['P4f'])
    out.append('forward |g|>=2 (incl. Euclid) without wiggle: worst %+.4f over %d; with wiggle (pair not adjacent): worst %+.4f over %d.'
               % (max(wg[0]) if wg[0] else float('nan'), len(wg[0]), max(wg[1]) if wg[1] else float('nan'), len(wg[1])))
    # per-n windows for the height potentials
    out.append('\n## Worst ratio over windows of w macro-steps, by rank n (P3 = product of heights; P4f* = wiggle-invariant P4)\n')
    out.append('| n | runs | macro-steps | P3 w=1 | P3 w=2 | P3 w=3 | P3 w=n | P3 w=2n | P4f* w=1 | P4f* w=n | P4f* w=2n |')
    out.append('|---|---|---|---|---|---|---|---|---|---|---|')
    for n in sorted(set(r['n'] for r in runs)):
        Rn = [r for r in runs if r['n'] == n]; row = []
        for nm, ws in (('P3', (1, 2, 3, n, 2 * n)), ('P4f*', (1, n, 2 * n))):
            for w in ws:
                m = None
                for r in Rn:
                    v = [p[nm] for p in r['P']]
                    for i in range(len(v) - w):
                        if v[i] is None or v[i + w] is None: continue
                        dl = v[i + w] - v[i]; m = dl if m is None or dl > m else m
                row.append(fmt(m))
        out.append('| %d | %d | %d | %s |' % (n, len(Rn), sum(len(r['P']) - 1 for r in Rn), ' | '.join(row)))
    # stalls of P3 (product of heights): steps where it drops by less than 1%
    out.append('\n## Stalls: macro-steps where P3 = prod h drops by less than 1% (and joint stalls with P4f / P4r / P4f*)\n')
    th = math.log10(0.99); stalls = collections.Counter(); stall_list = []; allst = collections.Counter(); joint = collections.Counter()
    for r in runs:
        P = r['P']
        for i in range(1, len(P)):
            c = cls(r['pot'][i]); allst[c] += 1
            if P[i]['P3'] - P[i - 1]['P3'] > th:
                stalls[c] += 1
                for nm in ('P4f', 'P4r', 'P4f*'):
                    if P[i][nm] - P[i - 1][nm] > th: joint[(c, nm)] += 1
                nxt = [P[j]['P3'] - P[i - 1]['P3'] for j in range(i, min(len(P), i + r['n'] + 1))]
                stall_list.append((r['n'], r['id'], r['at'], r['mode'], i, c, r['pot'][i][13], min(nxt), len(P) - 1 - i))
    out.append('| class | steps | P3 stalls | fraction | ...and P4f also stalls | ...and P4r also stalls | ...and P4f* also stalls |')
    out.append('|---|---|---|---|---|---|---|')
    for c in sorted(allst):
        out.append('| %s | %d | %d | %.4f | %d | %d | %d |' % (c, allst[c], stalls[c], stalls[c] / allst[c], joint[(c, 'P4f')], joint[(c, 'P4r')], joint[(c, 'P4f*')]))
    rec_after = [x[7] for x in stall_list if x[8] >= x[0]]
    out.append('\nafter a P3 stall with >= n further macro-steps, best P3 drop within the next n macro-steps: worst %+.4f decades (ratio %s) over %d stalls'
               % (max(rec_after) if rec_after else float('nan'), fmt(max(rec_after)) if rec_after else '-', len(rec_after)))
    mvs = [x[6] for x in stall_list if x[6]]
    if mvs:
        al = sorted(m[2] for m in mvs)
        out.append('\nstalled moves: log10(h_pivot/h_moved) ranges %+.2f .. %+.2f (median %+.2f); log10(h_new/h_moved) max %+.6f'
                   % (al[0], al[-1], al[len(al) // 2], max(m[3] for m in mvs)))
    json.dump([x[:7] for x in stall_list], open(os.path.join(D, 'stalls.json'), 'w'))
    # simply-laced episodes
    out.append('\n## Simply-laced episodes (maximal runs of consecutive |g|=1 macro-steps): length and net P4f change\n')
    ep = []
    for r in runs:
        i = 1; P = r['P']
        while i < len(P):
            if r['pot'][i][0] == 'fin':
                j = i
                while j < len(P) and r['pot'][j][0] == 'fin': j += 1
                ep.append((j - i, P[j - 1]['P4f'] - P[i - 1]['P4f'], r['n'], r['id'], r['mode'], i, max(P[k]['P4f'] - P[i - 1]['P4f'] for k in range(i, j))))
                i = j
            else: i += 1
    byl = collections.defaultdict(list)
    for e in ep:
        L, n = e[0], e[2]
        key = 'len <= n' if L <= n else ('n < len <= n^2' if L <= n * n else 'len > n^2')
        byl[key].append(e)
    out.append('| length class | episodes | max length | net P4f change: max / median | max rise inside the episode | episodes with net rise |')
    out.append('|---|---|---|---|---|---|')
    for key in ('len <= n', 'n < len <= n^2', 'len > n^2'):
        E = byl.get(key, [])
        if not E: out.append('| %s | 0 | - | - | - | - |' % key); continue
        nets = sorted(e[1] for e in E)
        out.append('| %s | %d | %d | %+.3f / %+.3f | %+.3f | %d |' % (key, len(E), max(e[0] for e in E), nets[-1], nets[len(nets) // 2], max(e[6] for e in E), sum(1 for x in nets if x > 0)))
    hist = collections.Counter(e[0] for e in ep)
    out.append('\nepisode length histogram: %s' % dict(sorted(hist.items())))
    # endpoints vs J
    out.append('\n## YES endpoints: smallest height and potentials against J = psi U^-1 psi^T (invariant)\n')
    sg = collections.Counter(r['signJ'] for r in yes)
    out.append('sign of J over YES runs: %s; max relative drift of J along a run: %.2e\n' % (dict(sg), max(r['Jrel'] or 0 for r in yes)))
    rows = []
    for r in yes:
        e = r['P'][-1]; s = r['P'][0]; lh = r['pot'][-1][5]; n = r['n']; lJ = r['logJ']
        rows.append(dict(minh=min(lh), maxh=max(lh), lJ=lJ, n=n, X=r['X'], P3e=e['P3'], P3s=s['P3'], P4e=e['P4f'], P4s=s['P4f'],
                         minh0=min(r['pot'][0][5]), sj=r['signJ']))
    def rng(f):
        v = [f(x) for x in rows]; return '%+.2f .. %+.2f' % (min(v), max(v))
    out.append('| quantity (log10) | range over YES endpoints |')
    out.append('|---|---|')
    out.append('| min_a h_a (end) | %s |' % rng(lambda x: x['minh']))
    out.append('| min_a h_a (start) | %s |' % rng(lambda x: x['minh0']))
    out.append('| log10 abs(J) | %s |' % rng(lambda x: x['lJ']))
    out.append('| 2 log min h_end - log abs(J) | %s |' % rng(lambda x: 2 * x['minh'] - x['lJ']))
    out.append('| 2 log max h_end - log abs(J) | %s |' % rng(lambda x: 2 * x['maxh'] - x['lJ']))
    out.append('| P3_end - (n/2) log abs(J) | %s |' % rng(lambda x: x['P3e'] - x['n'] / 2 * x['lJ']))
    out.append('| P3_end - P3_start | %s |' % rng(lambda x: x['P3e'] - x['P3s']))
    out.append('| P4f_end - P4f_start | %s |' % rng(lambda x: x['P4e'] - x['P4s']))
    out.append('| (min h_end) / X  [log10 min h per input bit] | %s |' % rng(lambda x: x['minh'] / max(x['X'], 1)))
    # variant rules
    out.append('\n## Variant move rules (mode a): fraction of YES instances reaching an acyclic endpoint\n')
    out.append('| rule | at | YES instances | reached YES | STUCK | CAP | max macros |')
    out.append('|---|---|---|---|---|---|---|')
    allr = collections.defaultdict(list)
    files = sorted(glob.glob(os.path.join(D, 'pot_fam*.jsonl'))) + sorted(glob.glob(os.path.join(D, 'potx_fam*.jsonl'))) + sorted(glob.glob(os.path.join(D, 'potb_fam*.jsonl')))
    for f in files:
        for l in open(f):
            d = json.loads(l)
            if 'error' in d: continue
            for r in d['runs']:
                if 'potx_' in f and r['rule'] != 'fwdfirst': continue
                if d['truth'] == 'YES' or (r['at'] == 'U'): allr[(r['rule'], r['mode'], r['at'])].append((d, r))
    # window behaviour of P3 / P4f / P4r under each variant (YES runs only)
    wv = {}
    for (rule, mode, at), L in allr.items():
        if mode != 'a': continue
        for d, r in L:
            if r['out'] != 'YES': continue
            P = [pots(x, d['n']) for x in r['pot']]
            for nm in ('P3', 'P4f', 'P4r'):
                for w in (1, 'n'):
                    ww = d['n'] if w == 'n' else w
                    for i in range(len(P) - ww):
                        dl = P[i + ww][nm] - P[i][nm]; key = (rule, nm, w)
                        if key not in wv or dl > wv[key]: wv[key] = dl
    for (rule, mode, at), L in sorted(allr.items()):
        if mode != 'a': continue
        L2 = [(d, r) for d, r in L if (at == 'U' or d['truth'] == 'YES')]
        c = collections.Counter(r['out'] for _, r in L2)
        out.append('| %s | %s | %d | %d | %d | %d | %d |' % (rule, at, len(L2), c['YES'], c['STUCK'], c['CAP'], max((r.get('macros', 0) for _, r in L2), default=0)))
    out.append('\nworst log10 ratio over windows (YES runs of each rule, both orders): P3 w=1 / w=n, P4f w=1 / w=n, P4r w=1 / w=n')
    for rule in sorted(set(k[0] for k in wv)):
        out.append('* %s: P3 %+.3f / %+.3f; P4f %+.3f / %+.3f; P4r %+.3f / %+.3f' % ((rule,) + tuple(wv.get((rule, nm, w), float('nan')) for nm in ('P3', 'P4f', 'P4r') for w in (1, 'n'))))
    open(os.path.join(D, 'potential.md'), 'w').write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
