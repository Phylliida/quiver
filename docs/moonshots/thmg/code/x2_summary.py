"""summary of x2 outputs: correctness flags, Lemma D' checks, counts vs X, per-rank top-reduction macro counts."""
import sys, json, glob, collections, math
files = sys.argv[1:] or sorted(glob.glob('/home/bepis/math/quiver-mutation/docs/moonshots/thmg/out/x2_*.jsonl'))
for fn in files:
    inst = 0; desc = 0; skip = collections.Counter(); bad = collections.Counter(); errs = collections.Counter()
    maxmac = 0; maxratio = 0; maxX = 0; dp_n = 0; dp_bad = 0; dp_max = 0; maxrun = 0; Dpos = 0; oldG = 0
    eprank = collections.defaultdict(lambda: [0, 0.0, 0, 0])   # r -> [count, max mac/(X+1), max mac, max fir]
    typs = collections.Counter(); a2 = [0, 0]; tl = collections.Counter(); naivecap = 0; secmax = 0
    bound_ok = True; maxEl = 0; worst_EG = 0
    for l in open(fn):
        r = json.loads(l)
        if 'runs' not in r:
            skip[str(r.get('skip', r.get('timeout', '?')))] += 1; continue
        if r.get('timeout'): skip['timeout'] += 1
        inst += 1
        for x in r['runs']:
            if 'err' in x: errs[x['err'][:40]] += 1; continue
            if 'zero' in x: skip['zero-run'] += 1; continue
            desc += 1
            if x['naive'] is False: bad['naive'] += 1
            if x['naive'] == 'cap': naivecap += 1
            if not x['ref_ok']: bad['ref'] += 1
            if not x['dp_ok']: dp_bad += 1
            dp_n += x['dp_n']; dp_max = max(dp_max, x['dp_max'] or 0)
            X = x['X']; mac = x['mac']; maxmac = max(maxmac, mac); maxX = max(maxX, X)
            maxratio = max(maxratio, mac / (X + 1))
            maxrun = max(maxrun, x['maxrun']); secmax = max(secmax, x.get('sec', 0))
            T = sum(x['T']); D = sum(x['D'])
            if D: Dpos += 1
            if any(e > T + 1 for e in x['E']): oldG += 1
            if T + D > x['Psi0'] + 1e-6: bad['T+D>Psi0'] += 1
            El = x['E']
            for lv in range(len(El)):
                if El[lv] > (El[lv - 1] if lv else 1) + x['T'][lv] + x['D'][lv]: bad['Erec'] += 1
            maxEl = max(maxEl, max(El))
            n = len(El)
            for e in x['eps']:
                lev, rr, typ, M1, M2, M3 = e[:6]; Xe = e[9]
                m = M1 + M2 + M3; d = eprank[rr]
                d[0] += 1; d[1] = max(d[1], m / (max(Xe, 0) + 1)); d[2] = max(d[2], m); d[3] = max(d[3], e[6] if e[6] >= 0 else 10 ** 18)
                typs[typ] += 1
                if typ == 'A~2': a2[0] += 1; a2[1] = max(a2[1], e[13] if len(e) > 13 else 0)
                if len(e) > 11 and rr >= 3 and typ == 'lor': tl[e[11]] += 1
    print('==', fn.split('/')[-1], 'instances', inst, 'descents', desc, 'skips', dict(skip), 'errors', dict(errs))
    print('   failures', dict(bad), '| naive capped', naivecap, '| Lemma D\' checks', dp_n, 'violations', dp_bad, 'max h_e/h_s', dp_max)
    print('   max macros', maxmac, 'max X', round(maxX, 1), 'max macros/(X+1)', round(maxratio, 3), 'max consecutive episodes', maxrun,
          'descents with D>0', Dpos, 'old bound E_l<=T+1 fails', oldG, 'max E_l', maxEl, 'max sec', secmax)
    print('   top reductions by rank r: count, max macro/(X_S+1), max macro, max firings:',
          {k: (v[0], round(v[1], 3), v[2], v[3] if v[3] < 10 ** 18 else 'huge') for k, v in sorted(eprank.items())})
    print('   S types:', dict(typs), '| A~2 episodes', a2[0], 'max walls jumped', a2[1], '| Lorentzian timelike f\':', dict(tl))
