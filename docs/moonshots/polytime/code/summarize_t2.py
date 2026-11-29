"""summary tables for t2_random / t2_search outputs. usage: summarize_t2.py FILE [FILE...]"""
import sys, json, collections


def load(fs):
    out = []
    for f in fs:
        for l in open(f):
            out.append(json.loads(l))
    return out


def main(fs):
    recs = [r for r in load(fs) if 'steps' in r]
    bad = [r for r in load(fs) if 'err' in r or 'timeout' in r or (r.get('verify') is not None and 'steps' in r)]
    print('records', len(recs), 'errors/timeouts/verify-failures', len(bad))
    print('end kinds', collections.Counter(r['end'] for r in recs))
    print('finite-run violations', sum(r.get('finrun_viol', 0) for r in recs), 'packets', sum(r.get('packets', 0) for r in recs))
    # by rank
    print('\nby rank: n, max steps/(X+1), max phases/(X+1), max resets/(X+1), max steps, mean steps/(X+1), max maxsel, max maxfin, max aff/(X+1)')
    by = collections.defaultdict(list)
    for r in recs:
        by[r['r']].append(r)
    for k in sorted(by):
        L = by[k]
        q = [r['steps'] / (r['X'] + 1) for r in L]
        print('r=%d %6d %7.3f %7.3f %7.3f %6d %7.3f %3d %4d %6.3f' % (
            k, len(L), max(q), max(r['phases'] / (r['X'] + 1) for r in L), max(r['resets'] / (r['X'] + 1) for r in L),
            max(r['steps'] for r in L), sum(q) / len(q), max(r['maxsel'] for r in L), max(r['maxfin'] for r in L),
            max(r['aff'] / (r['X'] + 1) for r in L)))
    print('\nby X: n, max steps/(X+1), max phases/(X+1), mean steps/(X+1)')
    byx = collections.defaultdict(list)
    for r in recs:
        byx[r['X']].append(r)
    for k in sorted(byx):
        L = byx[k]
        q = [r['steps'] / (r['X'] + 1) for r in L]
        print('X=%4d %6d %7.3f %7.3f %7.3f' % (k, len(L), max(q), max(r['phases'] / (r['X'] + 1) for r in L), sum(q) / len(q)))
    print('\nby category (cat prefix): n, max steps/(X+1), max phases/(X+1), mean steps/(X+1), affine macros total, max aff_fir')
    byc = collections.defaultdict(list)
    for r in recs:
        byc[r.get('cat', 'search').split(':')[0]].append(r)
    for k in sorted(byc):
        L = byc[k]
        q = [r['steps'] / (r['X'] + 1) for r in L]
        print('%-10s %6d %7.3f %7.3f %7.3f %7d %d' % (k, len(L), max(q), max(r['phases'] / (r['X'] + 1) for r in L),
                                                   sum(q) / len(q), sum(r['aff'] for r in L), max(r['aff_fir'] for r in L)))
    print('\nby number of negative eigenvalues: n, max steps/(X+1), max phases/(X+1), mean')
    byn = collections.defaultdict(list)
    for r in recs:
        byn[r['inert'][1]].append(r)
    for k in sorted(byn):
        L = byn[k]
        q = [r['steps'] / (r['X'] + 1) for r in L]
        print('neg=%d %6d %7.3f %7.3f %7.3f' % (k, len(L), max(q), max(r['phases'] / (r['X'] + 1) for r in L), sum(q) / len(q)))
    sl = [r for r in recs if isinstance(r.get('slp_aff'), dict) and r['slp_aff']['kind'] != 'cap']
    if sl:
        print('\nSLP (ugr slp_aff) comparison on %d games: max slp macros/(X+1) %.3f, mean %.3f; REDUCE/SLP ratio max %.2f mean %.2f'
              % (len(sl), max(r['slp_aff']['macros'] / (r['X'] + 1) for r in sl),
                 sum(r['slp_aff']['macros'] / (r['X'] + 1) for r in sl) / len(sl),
                 max(r['steps'] / max(1, r['slp_aff']['macros']) for r in sl),
                 sum(r['steps'] / max(1, r['slp_aff']['macros']) for r in sl) / len(sl)))
        print('  slp kinds', collections.Counter(r['slp_aff']['kind'] for r in sl),
              'slp caps/errors', sum(1 for r in recs if not isinstance(r.get('slp_aff'), dict) or r['slp_aff']['kind'] == 'cap'))
    print('\nworst 8 by steps/(X+1):')
    for r in sorted(recs, key=lambda r: -r['steps'] / (r['X'] + 1))[:8]:
        print('  seed %s cat %s r %d inert %s X %d steps %d phases %d resets %d single %d fin %d aff %d maxsel %d slp %s' % (
            r['seed'], r.get('cat', '-'), r['r'], r['inert'], r['X'], r['steps'], r['phases'], r['resets'], r['single'],
            r['fin'], r['aff'], r['maxsel'], r['slp_aff']['macros'] if isinstance(r.get('slp_aff'), dict) else r.get('slp_aff')))


if __name__ == '__main__':
    main(sys.argv[1:])
