"""SELECT example for the video: classes of Lambda(B), Perron vector signs at the winding order, the Perron rule."""
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
n = 5
B = [[0] * n for _ in range(n)]
for (u, v, w) in [(0, 1, 1), (1, 2, 2), (2, 0, 2), (3, 2, 1), (4, 3, 1)]:
    B[u][v] = w; B[v][u] = -w
cls = M.lambda_classes(B)
print('classes', len(cls))
lam0 = M.winding_order(B); O0 = M.orientation(B, lam0)
od0 = M.ExactOrder(B, M.linear_extension(n, O0), dominance=False)
zp = M.perron_vectors(od0)[0]
sg = [od0.R.sign(p) for p in zp]
mid = [float(sum(od0.R.bounds(p)) / 2) for p in zp]
print('lam0', lam0, 'O0', sorted(O0), 'z+ signs', sg, 'z+ approx', [round(x, 4) for x in mid])
Op = frozenset(((x, y) if sg[x] == sg[y] else (y, x)) for (x, y) in O0)
print('O+', sorted(Op), 'flip potential', M.flip_potential(B, O0, Op))
odp = M.ExactOrder(B, M.linear_extension(n, Op), dominance=False)
print('O+ passes', M.sign_test(odp, odp.lp))
passing = []
for o in cls:
    od = M.ExactOrder(B, o, dominance=False)
    if od.type == 'wild' and M.sign_test(od, od.lp): passing.append(sorted(M.orientation(B, o)))
print('classes passing lambda+ test:', len(passing), passing)
zp2 = M.perron_vectors(odp)[0]; print('z+ at O+ signs', [odp.R.sign(p) for p in zp2])
r = M.decide(B); print(r, r.reason if hasattr(r, 'reason') else '')
json.dump(dict(B=B, classes=len(cls), lam0=list(lam0), O0=sorted(O0), zsign=sg, zapprox=mid, Oplus=sorted(Op),
               passing=len(passing)), open('/home/bepis/math/quiver-mutation/video/data/select5.json', 'w'))

print('--- all classes ---')
rows = []
for o in cls:
    O = M.orientation(B, o)
    od = M.ExactOrder(B, M.linear_extension(n, O), dominance=False)
    z = M.perron_vectors(od)[0]; s = [od.R.sign(p) for p in z]
    approx = [float(sum(od.R.bounds(p)) / 2) for p in z]
    rule = frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O)
    rows.append(dict(O=sorted(O), signs=s, z=approx, rule_ok=(rule == Op), passes=M.sign_test(od, od.lp)))
    print(sorted(O), s, [round(x, 3) for x in approx], 'rule->O+', rule == Op, 'passes', rows[-1]['passes'])
json.dump(dict(B=B, classes=len(cls), Oplus=sorted(Op), rows=rows), open('/home/bepis/math/quiver-mutation/video/data/select5.json', 'w'))
