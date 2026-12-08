# Check FN Prop 5.6 on n-cycle quivers: which vertices are proper in the wiggle class, by winding number.
import itertools
def wind(n, edges_fwd, order):
    # cycle v0..v_{n-1}, edge i between v_i and v_{i+1}; edges_fwd[i]=True means v_i -> v_{i+1}
    pos = {v:i for i,v in enumerate(order)}
    w = 0
    for i in range(n):
        a, b = i, (i+1)%n
        if edges_fwd[i]:
            if pos[b] < pos[a]: w += 1
        else:
            if pos[a] < pos[b]: w -= 1
    return w
def proper_at(n, edges_fwd, order, j):
    pos = {v:i for i,v in enumerate(order)}
    # neighbors of j: j-1 (edge j-1), j+1 (edge j)
    ins, outs = [], []
    p, q = (j-1)%n, (j+1)%n
    # edge j-1 between p and j: fwd means p->j
    if edges_fwd[(j-1)%n]: ins.append(p)
    else: outs.append(p)
    if edges_fwd[j]: outs.append(q)
    else: ins.append(q)
    for i in ins:
        for k in outs:
            a,b,c = pos[i],pos[j],pos[k]
            if not ((a<b<c) or (b<c<a) or (c<a<b)): return False
    return True
bad = []
for n in range(3,7):
    for edges in itertools.product([True,False], repeat=n):
        r = sum(edges); l = n - r
        classes = {}
        for order in itertools.permutations(range(n)):
            classes.setdefault(wind(n, edges, order), []).append(order)
        for wv, orders in classes.items():
            for j in range(n):
                prop = any(proper_at(n, edges, o, j) for o in orders)
                fwdpath = edges[(j-1)%n] and edges[j]       # v_{j-1} -> v_j -> v_{j+1}
                bwdpath = (not edges[(j-1)%n]) and (not edges[j])  # v_{j-1} <- v_j <- v_{j+1}
                # paper's claims:
                if wv < r-1 and bwdpath and not prop: bad.append(('paper: wind<r-1 => bwd-path vertex proper', n, edges, wv, j))
                if wv > 1-l and fwdpath and not prop: bad.append(('paper: wind>1-l => fwd-path vertex proper', n, edges, wv, j))
                if wv == r-1 and bwdpath and prop: bad.append(('paper: wind=r-1 => bwd-path vertex NOT proper', n, edges, wv, j))
                if wv == 1-l and fwdpath and prop: bad.append(('paper: wind=1-l => fwd-path vertex NOT proper', n, edges, wv, j))
                # corrected claims
                if fwdpath and (prop != (wv < r-1)): bad.append(('corrected fwd fails', n, edges, wv, j))
                if bwdpath and (prop != (wv > 1-l)): bad.append(('corrected bwd fails', n, edges, wv, j))
from collections import Counter
print(Counter(b[0] for b in bad))
print([b for b in bad if b[0].startswith('paper')][:3])
