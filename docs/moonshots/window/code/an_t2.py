"""analysis of T2 outputs. usage: python3 an_t2.py FILES..."""
import sys, json
from collections import Counter, defaultdict

def main(files):
    C = Counter(); dist_best = Counter(); dist_worst = Counter(); nint = Counter(); per_n = defaultdict(Counter)
    lens = []; bad = []; spread = []; bestm_by_L = defaultdict(list)
    for f in files:
        for l in open(f):
            r = json.loads(l)
            if r.get('skip') or r.get('err'): continue
            n = r['n']; C['inputs'] += 1
            recs = [x for x in r['recs'] if x.get('type') == 'wild' and not x.get('deg')]
            G = [x for x in recs if x.get('G')]
            cert = [x for x in G if any(d['tri'] and d['cert0'] for d in x.get('desc', []))]
            C['classes'] += len(r['recs']); C['G_nonempty'] += len(G); C['cert_classes'] += len(cert)
            if not cert: C['inputs_no_cert'] += 1; bad.append(r.get('u'))
            if len(cert) < len(G): C['inputs_G_but_not_all_cert'] += 1
            for x in G:
                ok = [d for d in x['desc'] if d['tri'] and d['cert0']]
                if len(ok) < len(x['desc']): C['G_intervals_failing_descent'] += 1
                nint[len(x['iv'])] += 1
                for a, b in x['iv']:
                    if a is not None and b is not None and abs(a) < 1e300 and abs(b) < 1e300: lens.append(b - a)
                    else: C['tails'] += 1
                if x['bpx']: spread.append(x['bpx'][-1] - x['bpx'][0])
            if 'sigma' in r:
                tr = [x for x in r['recs'] if x.get('true')]
                if tr:
                    C['true_found'] += 1
                    if tr[0].get('G'): C['true_G_nonempty'] += 1
                    if tr[0] in cert: C['true_cert'] += 1
                else: C['true_not_in_classes'] += 1
            # min |m| over grid at certifying classes
            if cert:
                ms = []
                for x in cert:
                    ms.extend(abs(m) for m in x['minm'] if m is not None)
                best = min(ms) if ms else None
                # worst grid point at best class: for each class, max over grid of |m|; then min over classes
                worst = min(max(abs(m) for m in x['minm'] if m is not None) for x in cert if any(m is not None for m in x['minm'])) if ms else None
                dist_best[best] += 1; dist_worst[worst] += 1; per_n[n][best] += 1
                if 'L' in r: bestm_by_L[r['L']].append(best)
    print(dict(C))
    print('min over (cert class, grid s) of |m|:', sorted(dist_best.items(), key=lambda t: (t[0] is None, t[0])))
    print('min over cert classes of max over grid of |m|:', sorted(dist_worst.items(), key=lambda t: (t[0] is None, t[0])))
    print('per n (best |m|):', {k: dict(v) for k, v in sorted(per_n.items())})
    print('#good intervals per G-nonempty class:', dict(nint))
    if lens:
        lens.sort(); print('bounded good interval lengths (periods): n=%d min %.4f median %.3f max %.3f' % (len(lens), lens[0], lens[len(lens)//2], lens[-1]))
    if spread:
        spread.sort(); print('breakpoint spread (periods): median %.2f max %.2f' % (spread[len(spread)//2], spread[-1]))
    if bestm_by_L:
        print('best |m| by L:', {L: (max(v), round(sum(v)/len(v), 2)) for L, v in sorted(bestm_by_L.items())})
    if bad: print('inputs without certifying class:', bad[:10])

if __name__ == '__main__':
    main(sys.argv[1:])
