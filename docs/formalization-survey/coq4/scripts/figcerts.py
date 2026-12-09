# Certificates for the quivers of FN Ex 10.5-10.7: tree index in treeList, permutation sigma, Delta list.
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/coq4/scripts')
from trees import enumerate_trees, adj_of, canon, alex

def adj_arrows(n, arrows):
    A = [set() for _ in range(n)]
    for a, b in arrows: A[a].add(b); A[b].add(a)
    return A

def find_iso_adj(A, B):
    n = len(A); dA = [len(a) for a in A]; dB = [len(b) for b in B]
    s = [None]*n; used = [False]*n
    def ok(i, j):
        if dA[i] != dB[j]: return False
        return all((k in A[i]) == (s[k] in B[j]) for k in range(i))
    def bt(i):
        if i == n: return True
        for j in range(n):
            if not used[j] and ok(i, j):
                s[i] = j; used[j] = True
                if bt(i + 1): return True
                used[j] = False
        return False
    assert bt(0)
    return s

L = enumerate_trees(9)
F = json.load(open('/tmp/coq4/figs.json'))
Q = {
 'A6': (6, [(0,1),(1,2),(2,3),(3,4),(4,5)]),
 'D6': (6, [(0,2),(1,2),(2,3),(3,4),(4,5)]),
 'E6': (6, [(0,1),(1,3),(2,3),(3,4),(4,5)]),
 'treeL': (8, [(0,1),(1,2),(2,3),(4,1),(5,1),(6,2),(7,2)]),
 'treeR': (8, [(0,3),(1,3),(2,3),(3,4),(3,5),(5,6),(6,7)]),
}
for k in ['T4','T5','T6','F2aL','F2aR','F2bL','F2bR','F3aL','F3aR','F3bL','F3bR','F3cL','F3cR','F3cRdrawn']:
    Q[k] = (F[k]['n'], [tuple(a) for a in F[k]['arrows']])
canons = {n: [canon(adj_of(T)) for T in L[n]] for n in L}
for name, (n, arr) in Q.items():
    A = adj_arrows(n, arr)
    c = canon(A)
    idx = canons[n].index(c)
    T = L[n][idx]
    s = find_iso_adj(A, adj_of(T))
    print('%-10s n=%d idx=%2d T=%s sigma=%s arrows=%s' % (name, n, idx, T, s, arr))
    print('           delta=%s' % alex(T))
