"""(a) numerical checks of the transport formulas.
1. Lambda(B)/~ = Pretzel flip class of one element (compare with tools/tp_classes.classes).
2. T^T X_O0 T = X_O for every class (isometry).
3. T = g D, g = product of simple reflections of X_O0 along the flip path, D = diag((-1)^{#flips of x}).
4. c_O0 = -T_{v1}...T_{vn} for a topological order v of O0.
5. 'helix hypothesis': is there a basis (+-c^{i_x} e_x)_x of L_O0 (c = c_O0) with Gram matrix X_O ?  (search |i| <= J)
"""
import sys, random, json, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
sys.path.insert(0, "/home/bepis/math/quiver-mutation")
_argv = sys.argv[:]
import mutation_acyclic as M
from transport import *
import tp_classes
sys.argv = _argv

def helix_basis(X0, c, XO, J):
    """search signs eps_x and shifts i_x (i_0 = 0, |i_x| <= J) with eps_x eps_y (X0 c^{i_y - i_x})_{xy} = XO[x][y]."""
    n = len(X0); P = {0: I_(n)}
    ci = inv(c)
    for d in range(1, 2 * J + 1):
        P[d] = mm(P[d - 1], c); P[-d] = mm(P[-d + 1], ci)
    G = {d: mm(X0, P[d]) for d in P}
    order = list(range(n)); assign = {}
    def rec(t):
        if t == n: return dict(assign)
        x = order[t]
        for i in (range(-J, J + 1) if t else [0]):
            for e in ((1, -1) if t else (1,)):
                ok = True
                for y, (j, f) in assign.items():
                    if e * f * G[j - i][x][y] != XO[x][y] or e * f * G[i - j][y][x] != XO[y][x]: ok = False; break
                if ok:
                    assign[x] = (i, e)
                    r = rec(t + 1)
                    if r: return r
                    del assign[x]
        return None
    return rec(0)

def check(B, J=3, do_helix=True):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return dict(empty=True)
    cls = flip_class(B, lam0)
    ref = {orient(B, lam) for lam in tp_classes.classes(B)}
    mine = {r['O'] for r in cls}
    out = dict(n=n, classes=len(cls), same_as_tp=(ref == mine))
    O0 = cls[0]['O']; X0 = vcomp(B, O0); c = vcox(X0)
    out['iso'] = all(mm(mm(tr(r['T']), X0), r['T']) == vcomp(B, r['O']) for r in cls)
    # 4. Coxeter as product of transvections
    v = lin_ext(n, O0); P = I_(n)
    for x in v: P = mm(P, Tflip(B, x))
    out['cox_prod'] = (neg(P) == c)
    # 3. T = g D along BFS paths: recompute by replaying a path (BFS stores only T, so rebuild paths)
    ok3 = True
    paths = {O0: []}; queue = [O0]
    while queue:
        O = queue.pop(0)
        for x, d in [(x, 1) for x in sources(n, O)] + [(x, -1) for x in sinks(n, O)]:
            O2 = flip(O, x)
            if O2 not in paths: paths[O2] = paths[O] + [(x, d)]; queue.append(O2)
    for r in cls:
        g = I_(n); par = [0] * n; T = I_(n)
        for x, d in paths[r['O']]:
            g = mm(g, vrefl(X0, x)); par[x] ^= 1
            T = mm(T, Tflip(B, x) if d > 0 else Tflip_inv(B, x))
        D = [[(-1) ** par[i] if i == j else 0 for j in range(n)] for i in range(n)]
        if mm(g, D) != T or mm(mm(tr(T), X0), T) != vcomp(B, r['O']): ok3 = False
    out['T=gD'] = ok3
    if do_helix:
        hb = [helix_basis(X0, c, vcomp(B, r['O']), J) is not None for r in cls]
        out['helix_ok_classes'] = sum(hb)
    return out

def tail_quiver(tri, tail, orients):
    n = 3 + tail; B = [[0] * n for _ in range(n)]
    a, b, c = tri; B[0][1], B[1][2], B[2][0] = a, b, c
    for i in range(tail):
        u, v = (2 + i, 3 + i); B[u][v] = 1 if orients[i] else -1
    for i in range(n):
        for j in range(n):
            if B[i][j]: B[j][i] = -B[i][j]
    return B

if __name__ == '__main__':
    rnd = random.Random(1)
    tests = []
    tests.append(('ex7.7', [[0,1,-2,0,0],[-1,0,2,0,0],[2,-2,0,-1,0],[0,0,1,0,-1],[0,0,0,1,0]]))
    for n in (3, 4, 5, 6):
        for _ in range({3: 30, 4: 30, 5: 20, 6: 8}[n]):
            while True:
                B = M.from_upper(tuple(rnd.randint(-2, 2) for _ in range(n * (n - 1) // 2)), n)
                if M.is_connected(B) and not M.is_acyclic(B): break
            tests.append(('rand%d' % n, B))
    for t in (1, 2, 3):
        for o in itertools.product((0, 1), repeat=t): tests.append(('tail%d' % t, tail_quiver((1, 2, 2), t, o)))
    agg = {}
    for name, B in tests:
        r = check(B, J=3 if len(B) <= 5 else 2)
        key = name
        a = agg.setdefault(key, dict(cases=0, empty=0, classes=0, same=0, iso=0, cox=0, gD=0, helix_all=0, helix_some=0, helix_classes=0))
        a['cases'] += 1
        if r.get('empty'): a['empty'] += 1; continue
        a['classes'] += r['classes']; a['same'] += r['same_as_tp']; a['iso'] += r['iso']; a['cox'] += r['cox_prod']
        a['gD'] += r['T=gD']; a['helix_all'] += (r['helix_ok_classes'] == r['classes']); a['helix_some'] += (r['helix_ok_classes'] > 1)
        a['helix_classes'] += r['helix_ok_classes']
        if name == 'ex7.7': print('ex7.7', r)
    for k, a in agg.items(): print(k, a, flush=True)
