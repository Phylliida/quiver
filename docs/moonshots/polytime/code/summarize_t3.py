"""summary of t3_frames outputs, grouped by n.  usage: summarize_t3.py FILE [FILE...]"""
import sys, json, collections, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from reduce import c_bound

by = collections.defaultdict(lambda: collections.defaultdict(list))
inst = collections.Counter()
skips = collections.Counter()
tos = collections.Counter()
for f in sys.argv[1:]:
    for l in open(f):
        r = json.loads(l)
        n = r.get('n')
        if n is None:
            continue
        inst[n] += 1
        if 'skip' in r:
            skips[n] += 1
        if 'timeout' in r:
            tos[n] += 1
        for rr in r.get('runs', []):
            rr['_seed'] = r['seed']
            rr['_gen'] = r['gen']
            rr['_bits'] = r['log2beta']
            by[n]['all'].append(rr)

print('n | instances (skipped, timeout) | runs | zero-s | agree w/ ref | mismatch | NoProgress | errors | X max | '
      'macros max | macros/(X+1) max | SLP-ACCEL-R macros max | same end as SLP-ACCEL-R | REDUCE steps/episode max | '
      'phases/ep max | resets/ep max | episodes | eps with >=2 neg | eps with affine macro | max REDUCE steps/(X_ep+1)')
for n in sorted(by):
    R = by[n]['all']
    good = [rr for rr in R if 'mac' in rr]
    eps = [e for rr in good for e in rr['eps']]
    zero = sum(1 for rr in R if 'zero' in rr)
    nop = sum(1 for rr in R if 'noprog' in rr)
    err = sum(1 for rr in R if 'err' in rr)
    agree = sum(1 for rr in good if rr.get('ref_ok'))
    mism = sum(1 for rr in good if not rr.get('ref_ok'))
    slpm = [rr['slp_mac'] for rr in good if 'slp_mac' in rr]
    same = sum(1 for rr in good if rr.get('slp_same'))
    print('%d | %d (%d, %d) | %d | %d | %d | %d | %d | %d | %.0f | %d | %.3f | %s | %d/%d | %d | %d | %d | %d | %d | %d | %.3f' % (
        n, inst[n], skips[n], tos[n], len(R), zero, agree, mism, nop, err, max(rr['X'] for rr in good),
        max(rr['mac'] for rr in good), max(rr['mac'] / (rr['X'] + 1) for rr in good), max(slpm) if slpm else '-',
        same, len(good), max(rr['maxep'] for rr in good), max(rr['maxph'] for rr in good),
        max(rr['maxres'] for rr in good), len(eps), sum(1 for e in eps if e[8] >= 2), sum(1 for rr in good for e in rr['eps'] if e[5] > 0),
        max(e[2] / (max(e[6], 0) + 1) for e in eps) if eps else 0))
    # theorem accelr count with c(r)
    worst = max(good, key=lambda rr: rr['mac'] / (rr['X'] + 1))
    X = worst['X']
    cap = n * X + (n * X + 1) * sum(c_bound(r) * (X + 1) for r in range(1, n))
    print('   worst mac/(X+1): seed %s gen %s s %s X %.1f mac %d (SLP-ACCEL-R %s); Theorem-accelr count with c(r) at this X: %.3e'
          % (worst['_seed'], worst['_gen'], worst['s'], X, worst['mac'], worst.get('slp_mac'), cap))
    w2 = max(good, key=lambda rr: rr['mac'])
    print('   most macros: seed %s gen %s s %s X %.1f mac %d (SLP-ACCEL-R %s) T %s E %s D %s'
          % (w2['_seed'], w2['_gen'], w2['s'], w2['X'], w2['mac'], w2.get('slp_mac'), w2['T'], w2['E'], w2['D']))
    # caps of STOPPING-CONDITION A.1 (log2 beta ~ bits): X_* = ceil(5 n^4 log2(n A)), T_cap, log2 E_* <= 6 n^5 ln(nA)/ln 2
    qT = 0.0
    qE = 0.0
    for rr in good:
        l2nA = rr['_bits'] + math.log2(n) + 1
        Xs = math.ceil(5 * n ** 4 * l2nA)
        Tcap = n * Xs + (n * Xs + 1) * sum(c_bound(r) * (Xs + 1) for r in range(1, n))
        qT = max(qT, rr['mac'] / Tcap)
        if 'maxbits' in rr:
            qE = max(qE, rr['maxbits'] / (6 * n ** 5 * l2nA))
    print('   max macros/T_cap = %.3e; max (entry bits)/(log2 E_* bound) = %.3e (runs with entry tracking: %d)'
          % (qT, qE, sum(1 for rr in good if 'maxbits' in rr)))
    rr_mac = [(rr['mac'], rr.get('slp_mac')) for rr in good if 'slp_mac' in rr]
    print('   REDUCE-ACCEL-R macros vs SLP-ACCEL-R: fewer %d, equal %d, more %d; max ratio %.2f'
          % (sum(1 for a, b in rr_mac if a < b), sum(1 for a, b in rr_mac if a == b), sum(1 for a, b in rr_mac if a > b),
             max(a / max(1, b) for a, b in rr_mac)))
    # episode distribution by r
    byr = collections.defaultdict(list)
    for e in eps:
        byr[e[1]].append(e)
    print('   episodes by r: ' + ', '.join('r=%d: %d eps, max steps %d, max phases %d, max resets %d, affine %d' % (
        k, len(v), max(e[2] for e in v), max(e[3] for e in v), max(e[4] for e in v), sum(1 for e in v if e[5] > 0))
        for k, v in sorted(byr.items())))
