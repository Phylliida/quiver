import json, sys
d=json.load(open(sys.argv[1]))
pend=[d['pend'][str(a)] for a in range(10)]
rows=[]
for a in range(10):
    row=[]
    for b in range(10):
        if a<b: row.append(d['pair']['%d_%d'%(a,b)])
        else: row.append([1]*10)
    rows.append(row)
def vec(v): return '![' + ', '.join(map(str,v)) + ']'
print('/-- Witnesses for `T(1,2,6)` plus a pendant at vertex `a` (vertex `10`). -/')
print('def pendW : Fin 10 → Fin 11 → ℤ := ![' + ',\n  '.join(vec(v) for v in pend) + ']')
print()
print('/-- Witnesses for `T(1,2,6)` with the entry `{a,b}` (`a < b`) lowered by one (dummy for `a ≥ b`). -/')
print('def pairW : Fin 10 → Fin 10 → Fin 10 → ℤ := ![' + ',\n  '.join('![' + ', '.join(vec(v) for v in row) + ']' for row in rows) + ']')
