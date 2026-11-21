"""Re-run flagged U's (FLAG lines of hunt/select logs) with the relative-threshold beacon (core.beacon_rel)."""
import sys, re
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
seen = set(); tally = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        if not line.startswith('FLAG'): continue
        m = re.search(r's=(\S+)', line); s = m.group(1)
        if 'U= ' in line: Us = line.split('U= ')[1]
        else: Us = line[line.index('[['):]
        depth = 0
        for i, ch in enumerate(Us):
            if ch == '[': depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0: Us = Us[:i + 1]; break
        key = (Us, s)
        if key in seen: continue
        seen.add(key)
        U = eval(Us)
        out, v = core.ladder(U, s, cap=4000)
        trip = any(i['triple'] for _, i in out) if out else False
        k = v.split(':')[0] + ('/tri' if trip else '/notri')
        tally[k] = tally.get(k, 0) + 1
        if v not in ('halt',) and not v.startswith('noeig'):
            vd = core.vdata(U)
            print('STILL', k, 's=' + s, U, core.summarize(out, v), 'dimV', vd.get('dimV'), flush=True)
print('RECHECK SUMMARY', tally, flush=True)
