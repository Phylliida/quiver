"""Cyclic variant of the user's first-found adjacent descent: if no linear move is admissible, try
rotating the sequence ((g1..gn) -> (g2..gn, c^-1 g1) or (c gn, g1..g_{n-1})) and an adjacent move
involving the rotated vector; accept the first such combined move that strictly lowers the TOTAL height.
(Rotation keeps the Gram matrix unitriangular and the reflection product equal to c.)"""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
import robust_beacon as RB
from mpmath import mp, mpf
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('rng = random.Random')[0])

def coxeter_int(U):
    n = len(U); Ui = S.inv_unitri(U); return [[-sum(Ui[i][k] * U[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
def coxeter_inv_int(U):
    n = len(U); UiT = S.T(S.inv_unitri(U)); return [[-sum(UiT[i][k] * U[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def moves_involving(C, beacon, U, pos):
    """admissible linear moves (first-found order) on state C involving position pos; returns list of new states."""
    n = len(C); G = mat(C, U); out = []
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    ht = lambda v: sum(v[k]*beacon[k] for k in range(n))
    for a, b in itertools.combinations(range(n), 2):
        if pos not in (a, b): continue
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al*C[pivot][k] for k in range(n)]
            if abs(ht(r)) < ht(C[moved]) * (1 - mpf(10)**(-mp.dps//2)):
                v = [-x for x in r] if ht(r) < 0 else r
                new = list(rows); new[p], new[p+1] = (v, C[a]) if moved == b else (C[b], v)
                out.append(new)
    return out

def cyclic_step(C, beacon, U, cm, cinv):
    nxt = first_found(C, beacon, U)
    if nxt is not None: return nxt, 'lin'
    n = len(C); ht = lambda v: sum(v[k]*beacon[k] for k in range(n)); tot = sum(ht(v) for v in C)
    norm = lambda v: [-x for x in v] if ht(v) < 0 else v
    rot1 = C[1:] + [norm([sum(cinv[i][k]*C[0][k] for k in range(n)) for i in range(n)])]
    rot2 = [norm([sum(cm[i][k]*C[-1][k] for k in range(n)) for i in range(n)])] + C[:-1]
    for R, pos in ((rot1, n-1), (rot2, 0)):
        for W in moves_involving(R, beacon, U, pos):
            if sum(ht(v) for v in W) < tot * (1 - mpf(10)**(-mp.dps//2)): return W, 'cyc'
    return None, None

def run_cyclic(U, s, cap):
    n = len(U); bv, err = RB.beacon(U, s)
    if err: return err
    cm, cinv = coxeter_int(U), coxeter_inv_int(U)
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    ncyc = 0
    for st in range(cap):
        nxt, kind = cyclic_step(C, bv, U, cm, cinv)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall', st, ncyc)
        ncyc += (kind == 'cyc'); C = nxt
    return ('cap', cap, ncyc)

def all_linear(C, beacon, U):
    out = []
    for pos in range(len(C)):
        for W in moves_involving(C, beacon, U, pos):
            if W not in out: out.append(W)
    return out

def greedy_cyclic_step(C, beacon, U, cm, cinv, use_cyc=True):
    n = len(C); ht = lambda v: sum(v[k]*beacon[k] for k in range(n)); tot = sum(ht(v) for v in C)
    norm = lambda v: [-x for x in v] if ht(v) < 0 else v
    cands = [(W, 'lin') for W in all_linear(C, beacon, U)]
    if use_cyc:
        rot1 = C[1:] + [norm([sum(cinv[i][k]*C[0][k] for k in range(n)) for i in range(n)])]
        rot2 = [norm([sum(cm[i][k]*C[-1][k] for k in range(n)) for i in range(n)])] + C[:-1]
        for R, pos in ((rot1, n-1), (rot2, 0)):
            cands += [(W, 'cyc') for W in moves_involving(R, beacon, U, pos)]
    best = None
    for W, kind in cands:
        e = sum(ht(v) for v in W)
        if e < tot * (1 - mpf(10)**(-mp.dps//2)) and (best is None or e < best[0]): best = (e, W, kind)
    return (best[1], best[2]) if best else (None, None)

def run_greedy_cyclic(U, s, cap, use_cyc=True):
    n = len(U); bv, err = RB.beacon(U, s)
    if err: return err
    cm, cinv = coxeter_int(U), coxeter_inv_int(U)
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    ncyc = 0
    for st in range(cap):
        nxt, kind = greedy_cyclic_step(C, bv, U, cm, cinv, use_cyc)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall', st, ncyc)
        ncyc += (kind == 'cyc'); C = nxt
    return ('cap', cap, ncyc)
