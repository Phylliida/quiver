import sys, itertools, json
import networkx as nx
from networkx.algorithms import isomorphism as iso
def mat(n, arrows):
    B=[[0]*n for _ in range(n)]
    for (i,j,w) in arrows:
        B[i][j]+=w; B[j][i]-=w
    return B
def mutate(B,k):
    n=len(B); C=[row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else:
                C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
def graph(B):
    n=len(B); G=nx.DiGraph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if B[i][j]>0: G.add_edge(i,j,w=B[i][j])
    return G
def key(B):
    # invariant hash
    n=len(B)
    degs=sorted(tuple(sorted(B[i])) for i in range(n))
    return tuple(degs)
def mclass(B0):
    reps=[]; buckets={}
    def find(B):
        k=key(B); G=graph(B)
        for idx in buckets.get(k,[]):
            GM=iso.DiGraphMatcher(graph(reps[idx]),G,edge_match=lambda a,b:a['w']==b['w'])
            if GM.is_isomorphic(): return idx
        return None
    def add(B):
        reps.append(B); buckets.setdefault(key(B),[]).append(len(reps)-1); return len(reps)-1
    add(B0); i=0
    while i<len(reps):
        B=reps[i]
        for k in range(len(B)):
            C=mutate(B,k)
            if find(C) is None: add(C)
        i+=1
    return reps
E6=mat(8,[(0,2,1),(0,3,1),(0,5,1),(1,2,1),(2,7,1),(3,7,1),(4,3,1),(5,7,1),(6,5,1),(7,0,2)])
# vertices: 0=T,1=A,2=B,3=C,4=D,5=E,6=F,7=Bot
E7=mat(9,[(0,3,1),(0,4,1),(0,5,1),(1,2,1),(2,3,1),(3,8,1),(4,8,1),(5,8,1),(6,5,1),(7,6,1),(8,0,2)])
# 0=T,1=c1,2=c2,3=c3,4=c5,5=c6,6=c7,7=c8,8=Bot
E8=mat(10,[(0,2,1),(0,3,1),(0,4,1),(1,2,1),(2,9,1),(3,9,1),(4,9,1),(5,4,1),(6,5,1),(7,6,1),(8,7,1),(9,0,2)])
# 0=T,1=c1,2=c2,3=c4,4=c5,5=c6,6=c7,7=c8,8=c9,9=Bot
name=sys.argv[1]
B0={'E6':E6,'E7':E7,'E8':E8}[name]
reps=mclass(B0)
print(name,len(reps))
json.dump(reps,open(f'/tmp/coq3/ell/{name}.json','w'))
