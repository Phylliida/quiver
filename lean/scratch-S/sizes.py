# Exact sizes for every combination of the reductions (A), (B), (C) (closed forms of BLUEPRINT-S §5).
def ntOf(m):  # Tang.NT / Exec.ntOf: 4m + 4(2m+4)^2 + 7(2m+4)
    return ((m*2*2 + (m*2+2*2)*(m*2+2*2)*4) + (m*2+2*2)) + (m*2+2*2)*(2*3)
def ntS(m):   # slim instance (A): |Kp| + 4|P| + |Fr| + |Tri| = 4m + 4(8m+6) + (2m+4) + 6(2m+4)
    return m*2*2 + (m*2*4 + 6)*4 + (m*2 + 2*2) + (m*2 + 2*2)*(2*3)
def quads_tm0(nQ, nS): return (3*nQ + 2)*(nS + 1)
def quads_std(Q, nS):  return (2*Q + 2)*(nS + 1)
def sizes(quads, A, B):
    R = 4*quads + 2
    k = 2 if B else quads + 4
    m = (4 + 2*k)*(1 + R)
    N = ntS(m) if A else ntOf(m)
    return dict(quads=quads, k=k, rels=R, mT=m, N=N)
machines = [
    ("Antihydra", dict(std=(6, 2))),
    ("K211", dict(std=(212, 2))),
    ("K215", dict(std=(216, 2))),
    ("universal", dict(tm0=(416006, 1250))),
]
rows = []
for name, spec in machines:
    for C in (False, True):
        for B in (False, True):
            for A in (False, True):
                if 'std' in spec:
                    Q, nS = spec['std']
                    q = quads_std(Q, nS) if C else quads_tm0(3*Q, nS)
                else:
                    if C: continue
                    nQ, nS = spec['tm0']; q = quads_tm0(nQ, nS)
                s = sizes(q, A, B)
                tag = ''.join(x for x, f in (('A', A), ('B', B), ('C', C)) if f) or '-'
                rows.append((name, tag, s))
order = {'-':0,'A':1,'B':2,'AB':3,'C':4,'AC':5,'BC':6,'ABC':7}
rows.sort(key=lambda r: ([m[0] for m in machines].index(r[0]), order[r[1]]))
print("| machine | reductions | quads | gens k | relators | mT | N |")
print("|---|---|---|---|---|---|---|")
for name, tag, s in rows:
    print(f"| {name} | {tag} | {s['quads']:,} | {s['k']:,} | {s['rels']:,} | {s['mT']:,} | {s['N']:,} |")
# sanity: the committed Antihydra numbers
assert sizes(168, False, False) == dict(quads=168, k=172, rels=674, mT=234900, N=882867421892)
assert sizes(quads_tm0(648, 2), False, False)['N'] == 1192230258481367372   # zfTable215_N (committed)
print("K215 with 215 states (halt label dropped):", {t: sizes(quads_std(215, 2), 'A' in t, 'B' in t)['N'] for t in ('C','AC','BC','ABC')})
# pruned (C+) Antihydra: 33 quadruples
for A in (False, True):
    for B in (False, True):
        s = sizes(33, A, B); print("Antihydra C+ (pruned)", 'A' if A else '', 'B' if B else '', s)
# closed forms
import sys
m = 7; assert ntS(m) == 50*m + 52
q = 1296; assert sizes(q, True, True)['N'] == 1600*q + 1252
print("approx main-block nonzeros (upper triangle) ~ 8 mT^2:",
      {n: f"{8*sizes(quads_std(*sp['std']),True,True)['mT']**2:.3e}" for n, sp in machines[:3]})
