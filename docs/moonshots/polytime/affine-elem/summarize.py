"""Summaries of test outputs (test_elem / exhaustive jsonl) and scaling outputs (scale jsonl).
usage: summarize.py tests FILE...   |   summarize.py scale FILE..."""
import sys, json, collections, math

C = collections.Counter


def tests(files):
    recs = []
    for f in files:
        recs += [json.loads(l) for l in open(f)]
    print('files', files)
    print('instances', len(recs), ' errors', sum('err' in r for r in recs), ' timeouts', sum('timeout' in r for r in recs),
          ' failing', sum(bool(r.get('fails')) for r in recs))
    print('end', dict(C(r.get('end') for r in recs)))
    print('naive_end', dict(C(r.get('naive_end') for r in recs)))
    print('(a) exhaust/dom state == naive:', sum(r.get('a_same', 0) for r in recs),
          ' random-order naive same:', sum(r.get('a_rand_same', 0) for r in recs))
    print('(b) replay', dict(C(r.get('replay') for r in recs)), ' replay_ev', dict(C(r.get('replay_ev') for r in recs)))
    print('(ra) comparisons', sum(r.get('ra_done', 0) for r in recs))
    print('(cl) closed', dict(C(r.get('closed') for r in recs)))
    print('level', dict(C(r.get('level') for r in recs)), ' nout', dict(C(r.get('nout', r.get('out')) for r in recs)))
    print('hmode', dict(C(r.get('hmode', r.get('h')) for r in recs)), ' Hmode', dict(C(r.get('Hmode') for r in recs)))
    print('typ', dict(sorted(C(r.get('typ') for r in recs).items())))
    print('ties: tL at an event', sum(r.get('tL_event', 0) for r in recs),
          '| bisection/endpoint queries at an event (instances)', sum(1 for r in recs if r.get('mid_event', 0)),
          '| final block > 1 letter', sum(1 for r in recs if r.get('block', 0) > 1),
          '| critical event with > 1 root', sum(1 for r in recs if r.get('block_full', 0) > 1))
    print('max block', max([r.get('block', 0) for r in recs] or [0]), ' max block_full',
          max([r.get('block_full', 0) for r in recs] or [0]), ' max event block (replay_ev)',
          max([r.get('ev_maxblk', 0) or 0 for r in recs] or [0]))
    print('T located', dict(C(r.get('T_where') for r in recs if r.get('end') == 'T')), ' T with equality p_s h_s == H:',
          sum(r.get('T_eq', 0) for r in recs))
    print('max letters', max([r.get('letters', 0) for r in recs] or [0]),
          ' letters>=1e4:', sum(1 for r in recs if r.get('letters', 0) >= 10 ** 4))
    bad = [r for r in recs if r.get('fails') or 'err' in r]
    for r in bad[:5]:
        print('BAD', r)


def scale(files):
    recs = []
    for f in files:
        recs += [json.loads(l) for l in open(f)]
    recs.sort(key=lambda r: (r['kind'], r['case'], r['X']))
    print('%-6s %-5s %5s %-8s %7s %6s %6s %8s %10s %12s %5s %5s %5s %5s %5s %8s %s' % (
        'type', 'case', 'X', 'end', 'log2len', 'bisect', 'ra', 'compose', 'letters', 'mult', 'tail', 'blk',
        'bExp', 'bMat', 'bSt', 'sec', 'closed'))
    for r in recs:
        o = r['ops']
        b = r['bits']
        print('%-6s %-5s %5d %-8s %7s %6s %6s %8s %10s %12s %5s %5s %5s %5s %5s %8s %s' % (
            r['kind'], r['case'], r['X'], r['end'], r['letters_log2'], r['bisect'], o.get('ra', 0), o.get('compose', 0),
            o.get('letter', 0), o.get('mult', 0), o.get('tail_max', 0), r.get('block', 0), b.get('ra_exponent', 0),
            b.get('ra_mat', 0), b.get('state', 0), r['sec'], r.get('closed')))
    # growth exponents: per (type, case) fit log(mult) vs log(X) between smallest and largest X
    print('\ngrowth (largest X vs smallest X): exponent e with mult ~ X^e; max-bit ratio bits/X')
    g = collections.defaultdict(list)
    for r in recs:
        if r['end'] != 'ERR' and r['ops'].get('mult'):
            g[(r['kind'], r['case'])].append(r)
    for k, rs in sorted(g.items()):
        rs.sort(key=lambda r: r['X'])
        a, z = rs[0], rs[-1]
        if a['X'] == z['X']:
            continue
        e = math.log(z['ops']['mult'] / a['ops']['mult']) / math.log(z['X'] / a['X'])
        e2 = math.log(max(1, z['ops'].get('ra', 1)) / max(1, a['ops'].get('ra', 1))) / math.log(z['X'] / a['X'])
        mb = max(max(r['bits'].values()) / r['X'] for r in rs)
        print('%-6s %-5s X %d..%d  mult exp %.2f  ra exp %.2f  maxbits/X <= %.2f  log2len/X at max X %.2f' % (
            k[0], k[1], a['X'], z['X'], e, e2, mb, z['letters_log2'] / z['X']))




def fits(files):
    """least-squares log-log slopes of op counts vs X, per (type, case, power), over runs ending in T."""
    import math
    recs = []
    for f in files:
        recs += [json.loads(l) for l in open(f)]
    g = collections.defaultdict(list)
    for r in recs:
        if r['end'] == 'T' and r['ops'].get('mult'):
            g[(r.get('power'), r['case'], r['kind'])].append(r)
    print('%-7s %-5s %-6s %-14s %6s %6s %6s %6s %8s %8s %8s' % ('power', 'case', 'type', 'X range', 'bisect', 'ra', 'compose', 'mult',
                                                         'bits/X', 'len/X', 'sec'))
    for k, rs in sorted(g.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2])):
        rs.sort(key=lambda r: r['X'])
        if len(rs) < 2:
            continue
        xs = [math.log(r['X']) for r in rs]

        def slope(key):
            ys = [math.log(max(1, r['ops'].get(key, 0) if key != 'bisect' else r['bisect'])) for r in rs]
            mx = sum(xs) / len(xs)
            my = sum(ys) / len(ys)
            return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        bx = max(max(r['bits'].values()) / r['X'] for r in rs)
        lx = min(r['letters_log2'] / r['X'] for r in rs)
        ys = [math.log(max(r['sec'], 1e-3)) for r in rs]
        print('%-7s %-5s %-6s %-14s %6.2f %6.2f %6.2f %6.2f %8.2f %8.2f %8.1f' % (
            k[0], k[1], k[2], '%d..%d' % (rs[0]['X'], rs[-1]['X']), slope('bisect'), slope('ra'), slope('compose'),
            slope('mult'), bx, lx, rs[-1]['sec']))


if __name__ == '__main__':
    {'tests': tests, 'scale': scale, 'fits': fits}[sys.argv[1]](sys.argv[2:])
