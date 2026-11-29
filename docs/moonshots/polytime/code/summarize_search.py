"""summary of t2_search outputs. usage: summarize_search.py FILE [FILE...]"""
import sys, json, collections

recs = []
for f in sys.argv[1:]:
    for l in open(f):
        recs.append(json.loads(l))
ok = [r for r in recs if 'scal' in r]
print('tasks', len(recs), 'ok', len(ok), 'err', sum('err' in r for r in recs), 'timeout', sum('timeout' in r for r in recs))
for X in (60, 120, 240, 480):
    rows = [(r, sc) for r in ok for sc in r['scal'] if sc['X'] == X]
    print('X=%3d  max steps/(X+1) %.3f  max phases/(X+1) %.3f  max resets/(X+1) %.3f  max maxsel %d  max maxfin %d' % (
        X, max(sc['steps'] / (X + 1) for _, sc in rows), max(sc['phases'] / (X + 1) for _, sc in rows),
        max(sc['resets'] / (X + 1) for _, sc in rows), max(sc['maxsel'] for _, sc in rows), max(sc['maxfin'] for _, sc in rows)))
# growth: steps(480)/steps(60) ratios
gr = []
for r in ok:
    s60 = next(sc for sc in r['scal'] if sc['X'] == 60)
    s480 = next(sc for sc in r['scal'] if sc['X'] == 480)
    if s60['steps'] >= 10:
        gr.append((s480['steps'] / s60['steps'], r['seed']))
gr.sort()
print('steps(480)/steps(60) for instances with >= 10 steps at X=60: min %.2f median %.2f max %.2f (linear growth would be ~7.9)' % (
    gr[0][0], gr[len(gr) // 2][0], gr[-1][0]))
print('by rank (X=480): max steps/(X+1), max phases/(X+1)')
by = collections.defaultdict(list)
for r in ok:
    sc = next(sc for sc in r['scal'] if sc['X'] == 480)
    by[r['r']].append(sc)
for k in sorted(by):
    print('  r=%d n=%d %.3f %.3f' % (k, len(by[k]), max(s['steps'] / 481 for s in by[k]), max(s['phases'] / 481 for s in by[k])))
sl = [r for r in ok if 'slp' in r]
if sl:
    q = [(sc['steps'] / max(1, s[2]), r['seed']) for r in sl for sc, s in zip(r['scal'], r['slp']) if s[1] != 'cap']
    print('REDUCE steps / SLP macros: max %.2f mean %.2f; SLP max macros/(X+1) %.3f' % (
        max(q)[0], sum(x for x, _ in q) / len(q),
        max(s[2] / (s[0] + 1) for r in sl for s in r['slp'] if s[1] != 'cap')))
print('worst 6 (phases/(X+1) at X=480):')
for r in sorted(ok, key=lambda r: -r['scal'][-1]['phases'])[:6]:
    print('  seed', r['seed'], 'obj', r['obj'], 'r', r['r'], 'inert', r['inert'], 'scal', [(s['X'], s['steps'], s['phases'], s['resets']) for s in r['scal']])
    print('     A', r['A'], 'p', r['p'], 'h', r['h'])
print('worst 6 (steps/(X+1) at X=480):')
for r in sorted(ok, key=lambda r: -r['scal'][-1]['steps'])[:6]:
    print('  seed', r['seed'], 'obj', r['obj'], 'r', r['r'], 'inert', r['inert'], 'scal', [(s['X'], s['steps'], s['phases'], s['resets'], s['fin']) for s in r['scal']])
    print('     A', r['A'], 'p', r['p'], 'h', r['h'])
