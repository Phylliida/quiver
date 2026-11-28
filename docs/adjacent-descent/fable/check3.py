import sys, json; sys.path.insert(0, '.')
from adjrun import *
from rules2 import *
# evaders at their special psi (whole state = block)
phi = None
def run_psi(U, bv, cap, dps):
    mp.dps = dps; n = len(U); A0 = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    C = start_state(U, bv); first = {}
    for st in range(cap+1):
        G = gram(C, U); S = sym(G); h = [sum(C[i][k]*bv[k] for k in range(n)) for i in range(n)]
        if 'pair' not in first and rule_pair(S, h): first['pair'] = st
        if 'ts' not in first and rule_ts(S): first['ts'] = st
        if 'icc' not in first and rule_icc(C, S, h, A0): first['icc'] = st
        if 'eig' not in first and rule_eig(C, U, h): first['eig'] = st
        if 'cox3' not in first and rule_cox3(C, U, S): first['cox3'] = st
        nxt = first_found(C, bv, U, G)
        if nxt is None: return 'halt', st, first, h
        C = nxt[0]
    return 'cap', cap, first, h
mp.dps = 120
ph = (1+mp.sqrt(5))/2; r3 = mp.sqrt(3)
for U, bv in (([[1,2,2],[0,1,-2],[0,0,1]], [mpf(-1), ph-1, -(2-ph)]), ([[1,3,3],[0,1,-3],[0,0,1]], [-(2-r3), -(r3-1), mpf(-1)])):
    res, st, first, h = run_psi(U, bv, 400, 300)
    print('evader', U, res, st, first, 'final heights', [mp.nstr(x, 5) for x in h])
# U8 tubular loop at default s
U8 = [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],[0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]
Vb, chi, hpoly = V_basis(U8); print('U8 chi =', chi, 'dim V =', len(Vb))
res, st, first, hist, C = run(U8, cap=60, dps=200, rules=('pair','ts','icc','r3'), Vb=Vb, ts_maxk=4)
print('U8', res, st, first, 'max|G| at end', hist[-1][1])
