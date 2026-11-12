import sys, ast, re
sys.path.insert(0, 'src')
from e19_decide import *
from coq import proper_orders
n = 4; bound = 80
txt = open(sys.argv[1]).read().split('UNKNOWN-TRUTH')[1]
unk = [q for q, a in ast.literal_eval(txt[txt.index('['):].strip())]
# table poly -> set of refl classes (only for needed polys)
need = {}
info = []
for q in unk:
    B = mat_from_tuple(q, n); rows = []
    for p in proper_orders(q, n):
        U = companion(B, list(p)); s = spectral(U); cp = tuple(charpoly(coxeter(U)))
        rows.append((p, s[0], cp, U))
        if s[0] == 'wild': need[cp] = set()
    info.append((q, rows))
m = 6; wmax = int(bound**0.5)
def rec(pre, left):
    if len(pre) == m:
        B = mat_from_tuple(pre, n)
        U = companion(B, list(range(n))); cp = tuple(charpoly(coxeter(U)))
        if cp in need:
            seen = {0}; st = [0]
            while st:
                i = st.pop()
                for j in range(n):
                    if B[i][j] and j not in seen: seen.add(j); st.append(j)
            if len(seen) == n: need[cp].add(refl_class(B))
        return
    for w in range(0, wmax+1):
        if w*w > left: break
        rec(pre + (w,), left - w*w)
rec((), bound)
gp = []
for q, rows in info:
    print(q, [(p, t, cp, len(need.get(cp, ())) if t == 'wild' else '-') for p, t, cp, U in rows])
    for p, t, cp, U in rows:
        if t != 'wild': continue
        for c in sorted(need[cp]):
            U0 = companion(mat_from_tuple(c, n), list(range(n)))
            f = lambda M: '[' + ';'.join(','.join(str(x) for x in r) for r in M) + ']'
            gp.append('r=congrG(%s,%s,0); print("%s %s %s -> ", r[1]);' % (f(U), f(U0), q, p, c))
open(sys.argv[2], 'w').write('\\r src/e17_congr_general.gp\n' + '\n'.join(gp) + '\nquit\n')
print('gp tests', len(gp))
