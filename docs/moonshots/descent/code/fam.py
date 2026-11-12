"""Families of YES instances with known seed orders; descent measurements."""
import sys, json, math
import dlib
import mutation_acyclic as M

def greedy_to_acyclic(B, maxlen=10000):
    """greedy: mutate at the vertex minimising sum|b_ij| (no immediate repeat) until acyclic. -> path or None"""
    path = []; X = B; prev = None
    while not M.is_acyclic(X):
        if len(path) > maxlen: return None
        best = None
        for k in range(len(B)):
            if k == prev: continue
            Y = M.mutate(X, k); w = sum(abs(x) for r in Y for x in r)
            if best is None or w < best[0]: best = (w, k, Y)
        _, k, X = best; path.append(k); prev = k
    return path, X

def yes_instance(B, path_to_acyclic=None):
    """-> (B0 topologically labelled, path, pi) with run_path(B0, path) = B relabelled by pi (B'[a][b] = B[pi a][pi b])."""
    if path_to_acyclic is None:
        r = greedy_to_acyclic(B)
        if r is None: return None
        path, A = r
    else:
        path = path_to_acyclic; A = B
        for k in path: A = M.mutate(A, k)
        assert M.is_acyclic(A)
    n = len(B); pi = dlib.topo([[1 if (A[u][v] != 0 and u != v) else 0 for v in range(n)] for u in range(n)]) if False else None
    # topological order of A: sources first
    rem = set(range(n)); pi = []
    while rem:
        v = min(x for x in rem if all(A[w][x] <= 0 for w in rem)); pi.append(v); rem.discard(v)
    inv = {v: a for a, v in enumerate(pi)}
    B0 = [[A[pi[a]][pi[b]] for b in range(n)] for a in range(n)]
    rpath = [inv[k] for k in reversed(path)]
    Bt, C = dlib.run_path(B0, rpath)
    assert all(Bt[a][b] == B[pi[a]][pi[b]] for a in range(n) for b in range(n))
    return B0, rpath, Bt, C

def measure(B, path_to_acyclic=None, trace=False, all_s=True, extra_s=()):
    r = yes_instance(B, path_to_acyclic)
    B0, path, Bt, C = r
    sig = dlib.seed_order(B0, Bt, C)
    sp = dlib.Spec(Bt, sig)
    out = dict(B=M.upper(Bt), B0=M.upper(B0), dist=len(path), sigma=sig, type=sp.type,
               beta=max(abs(x) for r_ in Bt for x in r_), maxC=max(abs(x) for r_ in C for x in r_))
    if sp.type != 'wild': return out, sp, None
    out['rho'] = float(sp.rho)
    runs = []
    svals = list(sp.grid[1:]) if all_s else [sp.grid[1]]
    svals += list(extra_s)
    for s in svals:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < dlib.mp.mpf(10) ** -40: continue
        st, G, H = dlib.descent_f(sp.U, Phi, N_cap=10 ** 6, trace=trace)
        a = dlib.analyse_end(sp.U, G)
        m = dlib.certify_small(sp.od, G, 3) if a.get('tri') else None
        runs.append(dict(s=float(s), steps=st['steps'], kind=st['kind'], case1=st['case1'], case2=st['case2'],
                         alphas=st['alphas'], maxent=st['maxent'], H0max=st['H0max'], hmin=st['hmin'],
                         tri=a['tri'], ht0=a['ht0'], maxC0=a['maxC0'], maxG=a['maxG'], m=m, trace=st.get('trace')))
    out['runs'] = runs
    return out, sp, C
