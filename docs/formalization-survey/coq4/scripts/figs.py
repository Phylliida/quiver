# Figure quivers of FN Ex 10.5-10.7, relabelled in parent-array (BFS) order; Δ checks; tree indices.
import json, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/coq4/scripts')
from trees import canon, adj_of, alex, enumerate_trees
import sympy as sp
t = sp.symbols('t')

def P(s): return sp.Poly(sp.sympify(s.replace('^', '**')), t)

FIG = {
 # name: (arrows on named vertices, displayed Delta)
 'A6': ([('v1','v2'),('v2','v3'),('v3','v4'),('v4','v5'),('v5','v6')], 't^6 - t^5 + t^4 - t^3 + t^2 - t + 1'),
 'D6': ([('v1','v3'),('v2','v3'),('v3','v4'),('v4','v5'),('v5','v6')], 't^6 - t^5  - t + 1'),
 'E6': ([('v1','v2'),('v2','v4'),('v4','v5'),('v5','v6'),('v3','v4')], 't^6 - t^5 +t^3 - t + 1'),
 'T4': ([('p1','p2'),('p2','p3'),('p3','p4'),('b2','p2'),('b3','p3')], 't^6 - t^5 - t^4 + 2*t^3 - t^2 - t + 1'),
 'T5': ([('m1','m2'),('m2','m3'),('m3','m4'),('u2','m2'),('b2','m2')], 't^6 - t^5 - 2*t^4 + 4*t^3 - 2*t^2 - t + 1'),
 'T6': ([('t1','m2'),('t2','m2'),('m2','t3'),('m1','m2'),('m2','m3')], 't^6 - t^5 - 5*t^4 + 10*t^3 - 5*t^2 - t + 1'),
 'L8': ([('m1','m2'),('m2','m3'),('m3','m4'),('u2','m2'),('u3','m3'),('b2','m2'),('b3','m3')], 't^8 - t^7 - 5*t^6 + 13*t^5 - 16*t^4 + 13*t^3 - 5*t^2 - t + 1'),
 'R8': ([('u1','m2'),('u2','m2'),('m2','u3'),('m1','m2'),('m2','m3'),('m3','m4'),('m4','m5')], 't^8 - t^7 - 5*t^6 + 13*t^5 - 16*t^4 + 13*t^3 - 5*t^2 - t + 1'),
 'F2aL': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b1','b2'),('b2','a2'),('b3','b2')], 't^9 - t^8 - t^7 + 3*t^6 - 4*t^5 + 4*t^4 - 3*t^3 + t^2 + t - 1'),
 'F2aR': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b2','a2'),('b4','a4'),('b5','b4')], 't^9 - t^8 - t^7 + 3*t^6 - 4*t^5 + 4*t^4 - 3*t^3 + t^2 + t - 1'),
 'F2bL': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('b1','a2'),('b2','a2'),('b3','a3'),('b4','b3')], 't^9 - t^8 - 3*t^7 + 9*t^6 - 14*t^5 + 14*t^4 - 9*t^3 + 3*t^2 + t - 1'),
 'F2bR': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b3','a4'),('b4','a4'),('b5','a5')], 't^9 - t^8 - 3*t^7 + 9*t^6 - 14*t^5 + 14*t^4 - 9*t^3 + 3*t^2 + t - 1'),
 'F3aL': ([('a1','b2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b1','b2'),('b2','a2'),('b3','b2')], 't^9 - t^8 - 2*t^7 + 4*t^6 - 4*t^5 + 4*t^4 - 4*t^3 + 2*t^2 + t - 1'),
 'F3aR': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b2','a2'),('b4','a4'),('b5','a5')], 't^9 - t^8 - 2*t^7 + 4*t^6 - 4*t^5 + 4*t^4 - 4*t^3 + 2*t^2 + t - 1'),
 'F3bL': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b1','a2'),('b2','a2'),('b3','b2')], 't^9 - t^8 - 2*t^7 + 6*t^6 - 8*t^5 + 8*t^4 - 6*t^3 + 2*t^2 + t - 1'),
 'F3bR': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('a5','a6'),('b3','a3'),('b4','a4'),('b5','a5')], 't^9 - t^8 - 2*t^7 + 6*t^6 - 8*t^5 + 8*t^4 - 6*t^3 + 2*t^2 + t - 1'),
 'F3cL': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('b1','a2'),('b2','a2'),('b3','b2'),('b4','b3')], 't^9 - t^8 - 2*t^7 + 6*t^6 - 10*t^5 + 10*t^4 - 6*t^3 + 2*t^2 + t - 1'),
 'F3cR': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('b2','a2'),('b3','a3'),('b4','b3'),('b5','a4')], 't^9 - t^8 - 2*t^7 + 6*t^6 - 10*t^5 + 10*t^4 - 6*t^3 + 2*t^2 + t - 1'),
 # as typeset in the paper (b5 -> a5): a typo; its Delta differs
 'F3cRdrawn': ([('a1','a2'),('a2','a3'),('a3','a4'),('a4','a5'),('b2','a2'),('b3','a3'),('b4','b3'),('b5','a5')], 't^9 - t^8 - t^7 + 4*t^6 - 7*t^5 + 7*t^4 - 4*t^3 + t^2 + t - 1'),
}

def relabel(arrows):
    names = sorted({x for a in arrows for x in a})
    A = {x: set() for x in names}
    for a, b in arrows: A[a].add(b); A[b].add(a)
    root = names[0]
    order = [root]; i = 0
    while i < len(order):
        v = order[i]; i += 1
        for u in sorted(A[v]):
            if u not in order: order.append(u)
    idx = {v: k for k, v in enumerate(order)}
    par = [min(idx[u] for u in A[v]) for v in order[1:]]
    arr = [(idx[a], idx[b]) for a, b in arrows]
    return order, par, arr

def matB(n, arr):
    B = [[0]*n for _ in range(n)]
    for a, b in arr: B[a][b] += 1; B[b][a] -= 1
    return B

def comp(B):
    n = len(B); return sp.Matrix(n, n, lambda i, j: 1 if i == j else (-B[i][j] if i < j else 0))

if __name__ == '__main__':
    L = enumerate_trees(9)
    canons = {n: [canon(adj_of(T)) for T in L[n]] for n in L}
    out = {}
    for name, (arrows, D) in FIG.items():
        order, par, arr = relabel(arrows)
        n = len(order)
        assert all(par[k] <= k for k in range(n-1)), (name, par)
        B = matB(n, arr)
        U = comp(B)
        Dc = sp.Poly((t*U - U.T).det(), t)
        a = alex(par)
        ok = (Dc == P(D)) and (Dc.all_coeffs()[::-1] == a)
        idx = canons[n].index(canon(adj_of(par)))
        print(name, n, 'par', par, 'idx', idx, 'deltaOK', ok, 'order', order)
        out[name] = {'n': n, 'order': order, 'par': par, 'arrows': arr, 'idx': idx, 'delta': a}
    json.dump(out, open('/tmp/coq4/figs.json', 'w'))
