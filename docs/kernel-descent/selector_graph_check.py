# Check the prover's 9-state selector-stabilizer graph for the 23-vertex quiver.
# Hidden action of batch i on covectors: (q S_i)_j = q_j - q_i * H_ij  (reflection for the hidden Gram matrix H_h).
H=[[2,-24,-30,-18,-22],[-24,2,-18,-30,-22],[-30,-18,2,-24,-24],[-18,-30,-24,2,-22],[-22,-22,-24,-22,2]]
names='ABCDE'
def refl(q,i): return tuple(q[j]-q[i]*H[i][j] for j in range(5))
q0=(0,-1480,77,3,0)
q=q0
for ch in 'DABC': q=refl(q,names.index(ch))
print("q0 * S_{DABC} =", q, " (first four coords = -q0; fifth = q.k, as in the extension lemma)")
# Schreier graph of the orbit of q0, truncated at max|entry| <= CAP, then the Stallings core (prune leaves != q0)
CAP=10**7
adj={q0:set()}; todo=[q0]
while todo:
    x=todo.pop()
    for i in range(5):
        y=refl(x,i)
        if max(abs(t) for t in y)>CAP: continue
        if y not in adj: adj[y]=set(); todo.append(y)
        adj[x].add((i,y)); adj[y].add((i,x))
print("truncated orbit size:", len(adj))
loops={v for v in adj if any(y==v for _,y in adj[v])}
alive=set(adj)
changed=True
while changed:
    changed=False
    for v in list(alive):
        if v==q0 or v in loops: continue
        deg=sum(1 for _,y in adj[v] if y in alive and y!=v)
        if deg<=1: alive.discard(v); changed=True
core_edges={(min(v,y),max(v,y),i) for v in alive for i,y in adj[v] if y in alive and y!=v}
nloops=sum(1 for v in alive for i,y in adj[v] if y==v)
V=len(alive); Ed=len(core_edges)
print(f"core: {V} vertices, {Ed} non-loop edges, {nloops} loops; cycle rank (edges - vertices + 1) = {Ed-V+1}")
print("normalized stabilizer ≅ (C2)^{*loops} * F_{cycle rank}  ->", f"C2^*{nloops} * F_{Ed-V+1}", "(claimed C2*C2*C2*Z)")
