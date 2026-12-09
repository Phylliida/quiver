import sys, json, itertools
from networkx.algorithms import isomorphism as iso
import networkx as nx
sys.setrecursionlimit(10000)
def mutate(B,k):
    n=len(B); C=[row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else: C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
def graph(B):
    n=len(B); G=nx.DiGraph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if B[i][j]>0: G.add_edge(i,j,w=B[i][j])
    return G
def key(B): return tuple(sorted(tuple(sorted(r)) for r in B))
# orders: pos[v] = position
def eta(B,pos,v,w):
    if B[v][w]>0 and pos[w]<pos[v]: return 1
    if B[v][w]<0 and pos[v]<pos[w]: return -1
    return 0
def pot(B,pos1,pos2):
    # find g with eta2-eta1 = g v - g w on edges; None if impossible
    n=len(B); g=[None]*n
    for s in range(n):
        if g[s] is not None: continue
        g[s]=0; st=[s]
        while st:
            v=st.pop()
            for w in range(n):
                if B[v][w]!=0:
                    d=eta(B,pos2,v,w)-eta(B,pos1,v,w)  # = g v - g w
                    if g[w] is None: g[w]=g[v]-d; st.append(w)
                    elif g[v]-g[w]!=d: return None
    return g
def linproper(B,pos,k):
    n=len(B)
    return all((pos[i]<pos[k]) for i in range(n) if B[i][k]>0) and all(pos[k]<pos[j] for j in range(n) if B[k][j]>0)
def find_linproper(B,pos,k):
    # search orders p WEquiv pos with k linproper: try all permutations sorted... brute force over n! is big; 
    # heuristic: try rotations and moves of k: candidate positions arrays from all perms (n<=10 too big); use BFS over wiggle moves limited
    n=len(B)
    from collections import deque
    start=tuple(sorted(range(n),key=lambda v:pos[v]))  # order list
    seen={start}; dq=deque([start])
    while dq:
        o=dq.popleft()
        p=[0]*n
        for i,v in enumerate(o): p[v]=i
        if linproper(B,p,k): return p
        nb=[o[1:]+o[:1]]
        for a in range(n-1):
            if B[o[a]][o[a+1]]==0:
                nb.append(o[:a]+(o[a+1],o[a])+o[a+2:])
        for x in nb:
            if x not in seen:
                seen.add(x); dq.append(x)
                if len(seen)>200000: return None
    return None
def moveLast(pos,k):
    n=len(pos); keyv=[n if v==k else pos[v] for v in range(n)]
    order=sorted(range(n),key=lambda v:keyv[v]); p=[0]*n
    for i,v in enumerate(order): p[v]=i
    return p
def chordless_cycles(B):
    n=len(B); adj=[[w for w in range(n) if B[v][w]!=0] for v in range(n)]
    cyc=[]
    def ext(path):
        v=path[-1]
        for w in adj[v]:
            if w==path[0] and len(path)>=3:
                # chordless check
                ok=True
                for a in range(len(path)):
                    for b in range(a+2,len(path)):
                        if a==0 and b==len(path)-1: continue
                        if B[path[a]][path[b]]!=0: ok=False;break
                    if not ok: break
                if ok: cyc.append(list(path))
            elif w>path[0] and w not in path:
                # prune: w must not be adjacent to interior vertices except last
                if any(B[w][u]!=0 for u in path[1:-1]): continue
                if len(path)>=2 and B[w][path[0]]!=0 and False: pass
                ext(path+[w])
    for s in range(n): ext([s])
    return cyc
def wind(B,pos,c):
    t=0
    for i in range(len(c)):
        t+=eta(B,pos,c[i],c[(i+1)%len(c)])
    return t
def target(B,c):
    L=len(c)
    if all(B[c[i]][c[(i+1)%L]]>0 for i in range(L)): return 1
    if all(B[c[i]][c[(i+1)%L]]<0 for i in range(L)): return -1
    return 0
def lambda_order(B):
    n=len(B); cs=chordless_cycles(B)
    for perm in itertools.permutations(range(1,n)):
        o=(0,)+perm; p=[0]*n
        for i,v in enumerate(o): p[v]=i
        if all(wind(B,p,c)==target(B,c) for c in cs): return p
    return None
