"""Post-process sscan SPIKE lines: rerun at the refined s* (D = 60 and 120, cap 20000) and summarize the
tail of the run (pair, alpha, kind of the last 200 moves; min height)."""
import sys, re, collections
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sscan_lib
tally = collections.Counter()
for fn in sys.argv[1:]:
    for line in open(fn):
        if not line.startswith('SPIKE'): continue
        U = eval(line[6:line.index(']]') + 2]); s = re.search(r's\*~(\S+)', line).group(1)
        L = sscan_lib.lam(U)
        res = []
        for D in (60, 120):
            i = sscan_lib.run_at(U, *L, s, D, 20000, tail=200)
            ms = collections.Counter((m[0], m[1], m[3]) for m in i['moves'])
            top = ms.most_common(1)[0] if ms else None
            res.append((i['status'], i['steps'], top, float(min(i['h'])) / 10 ** D))
        same = res[0][:2] == res[1][:2]
        al2 = res[0][2] and res[0][2][0][2] == 2 and res[0][2][1] >= 150
        key = ('precision-independent' if same else 'PRECISION-DEPENDENT') + (' alpha2-translation' if al2 else ' other')
        tally[key] += 1
        print(key, U, 's*=' + s, res, flush=True)
print('SPIKE SUMMARY', dict(tally))
