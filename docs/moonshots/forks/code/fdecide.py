"""Combinatorial decider "unfork, then search the forkless sublevel set" (forks moonshot).

decide_comb(q, n) for a connected quiver:
  1. bad triangle (abundant cyclic 3-vertex subquiver with Markov constant C = a^2+b^2+c^2-abc <= 4) -> NO   [PROVED: BBH + heredity]
  2. unfork (Warkentin): 'center' -> NO [PROVED: Tree Lemma twice, every quiver is a fork, forks are not acyclic].
     (In a mutation-acyclic class every unforking step is entrywise non-increasing; an increase would expose a bad triangle.)
  3. BFS from the root through NON-forks Y with M(Y) <= m := M(root) (+ slack).  Acyclic quiver found -> YES with an explicit path
     (unfork chain + BFS path).  Bad triangle met -> NO [PROVED].  Component exhausted -> 'NO*' (conditional on Conjecture MH:
     every quiver of a mutation-acyclic class reaches an acyclic quiver through quivers of max entry <= its own).
Forks are skipped in step 3: a path entering a fork tree must leave it through the same bridge (Warkentin Tree Lemma), so it can be
shortened, staying in the sublevel set.
"""
import sys, time, json, itertools
from collections import deque
from fk import *


def bad_triangle(q, n, A=None):
    if A is None:
        A = mat(q, n)
    for i in range(n):
        for j in range(i + 1, n):
            a = A[i][j]
            if abs(a) < 2:
                continue
            for k in range(j + 1, n):
                b, c = A[j][k], A[k][i]
                if abs(b) < 2 or abs(c) < 2:
                    continue
                if (a > 0 and b > 0 and c > 0) or (a < 0 and b < 0 and c < 0):
                    x, y, z = abs(a), abs(b), abs(c)
                    if x * x + y * y + z * z - x * y * z <= 4:
                        return (i, j, k)
    return None


def vortex_nbhd(q, n, A=None):
    """Neville ATP Thm 4.5 (cf. Warkentin Rem 2.2): in a mutation-acyclic quiver In(v), Out(v) are acyclic. Returns v or None."""
    if A is None:
        A = mat(q, n)
    for v in range(n):
        ins = [a for a in range(n) if A[a][v] > 0]
        outs = [b for b in range(n) if A[v][b] > 0]
        if len(ins) >= 3 and not acyclic_on(A, ins):
            return v
        if len(outs) >= 3 and not acyclic_on(A, outs):
            return v
    return None


def has_proper_order(q, n, A=None):
    """exists a cyclic order with every vertex proper (every 2-path a->v->b goes clockwise a<v<b).
    None => not totally proper => not mutation-acyclic (Neville ATP Thm 1.1; FN COQ Def. of proper COQ)."""
    if A is None:
        A = mat(q, n)
    io = []
    for v in range(n):
        ins = [a for a in range(n) if A[a][v] > 0]
        outs = [b for b in range(n) if A[v][b] > 0]
        io.append([(a, b) for a in ins for b in outs])
    for rest in itertools.permutations(range(1, n)):
        perm = (0,) + rest
        pos = [0] * n
        for i, v in enumerate(perm):
            pos[v] = i
        ok = True
        for v in range(n):
            pv = pos[v]
            for a, b in io[v]:
                if not ((pv - pos[a]) % n < (pos[b] - pos[a]) % n):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return perm
    return None


def no_test(q, n, proper=True):
    A = mat(q, n)
    bt = bad_triangle(q, n, A)
    if bt:
        return 'bad triangle %s' % (bt,)
    v = vortex_nbhd(q, n, A)
    if v is not None:
        return 'cyclic In/Out at %d' % v
    if proper and has_proper_order(q, n, A) is None:
        return 'no proper cyclic order'
    return None


def components(q, n):
    A = mat(q, n)
    comp = []
    seen = set()
    for s in range(n):
        if s in seen:
            continue
        cc = [s]; seen.add(s); st = [s]
        while st:
            v = st.pop()
            for w in range(n):
                if A[v][w] != 0 and w not in seen:
                    seen.add(w); cc.append(w); st.append(w)
        comp.append(sorted(cc))
    return comp, A


def restrict(A, vs):
    return from_mat([[A[i][j] for j in vs] for i in vs])


def decide_comb(q, n, slack=0, limit=2 * 10 ** 6, timeout=None):
    """returns dict(answer in {'YES','NO','NO*','UNKNOWN'}, reason, path (for YES), stats)"""
    t0 = time.time()
    if n <= 2:
        return dict(answer='YES', reason='rank<=2', path=[], visited=0)
    nt = no_test(q, n, proper=(n <= 8))
    if nt:
        return dict(answer='NO', reason=nt, visited=0)
    uf = unfork(q, n)
    if uf['status'] == 'center':
        return dict(answer='NO', reason='center (all forks)', visited=0, depth=uf['steps'])
    root = uf['root']
    chain = uf['path']
    m = M(root) + slack
    nt = no_test(root, n, proper=(n <= 8))
    if nt:
        return dict(answer='NO', reason='root: ' + nt, visited=0, depth=len(chain))
    if is_acyclic(root, n):
        return dict(answer='YES', reason='root acyclic', path=chain, visited=1, depth=len(chain), m=m)
    par = {root: None}
    dq = deque([root])
    while dq:
        x = dq.popleft()
        for k in range(n):
            y = mutate(x, k, n)
            if y in par or M(y) > m:
                continue
            if is_fork(y, n):
                continue
            par[y] = (x, k)
            if is_acyclic(y, n):
                p = []
                z = y
                while par[z] is not None:
                    z, kk = par[z]
                    p.append(kk)
                p.reverse()
                return dict(answer='YES', reason='acyclic in sublevel set', path=chain + p, visited=len(par),
                            depth=len(chain), m=m, end=y)
            nt = no_test(y, n, proper=(n <= 6 and len(par) <= 2000))
            if nt:
                return dict(answer='NO', reason='in class: ' + nt, visited=len(par), depth=len(chain), m=m)
            dq.append(y)
            if len(par) >= limit or (timeout and time.time() - t0 > timeout):
                return dict(answer='UNKNOWN', reason='limit', visited=len(par), depth=len(chain), m=m)
    return dict(answer='NO*', reason='sublevel component exhausted', visited=len(par), depth=len(chain), m=m)


def decide(q, n, **kw):
    comps, A = components(q, n)
    res = []
    for cc in comps:
        r = decide_comb(restrict(A, cc), len(cc), **kw)
        r['vertices'] = cc
        res.append(r)
    order = {'NO': 0, 'NO*': 1, 'UNKNOWN': 2, 'YES': 3}
    ans = min((r['answer'] for r in res), key=lambda a: order[a])
    return ans, res


if __name__ == '__main__':
    q = tuple(json.loads(sys.argv[1]))
    n = nverts(q)
    t = time.time()
    a, res = decide(q, n)
    print(a, res, '%.3fs' % (time.time() - t))
