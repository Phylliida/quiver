import sys, json
sys.path.insert(0,'/tmp/coq3/ell')
from certlib import *
from collections import deque
name=sys.argv[1]
reps=json.load(open(f'/tmp/coq3/ell/{name}.json'))
n=len(reps[0]); N=len(reps)
buckets={}
for i,B in enumerate(reps): buckets.setdefault(key(B),[]).append(i)
def findiso(C):
    G=graph(C)
    for idx in buckets.get(key(C),[]):
        GM=iso.DiGraphMatcher(G,graph(reps[idx]),edge_match=lambda a,b:a['w']==b['w'])
        if GM.is_isomorphic(): return idx,GM.mapping
    raise Exception('noiso')
orders=[None]*N
orders[0]=lambda_order(reps[0])
assert orders[0] is not None
data=[None]*N
dq=deque([0]); bad=0
while dq:
    r=dq.popleft(); B=reps[r]
    ent={'C':B,'key':orders[r],'pkey':[],'g1':[],'t':[],'pi':[],'g2':[]}
    for k in range(n):
        p=find_linproper(B,orders[r],k)
        if p is None: print('notproper',r,k,flush=True); bad+=1; continue
        g1=pot(B,orders[r],p)
        C=mutate(B,k); q=moveLast(p,k)
        t,m=findiso(C); pi=[m[v] for v in range(n)]
        if orders[t] is None:
            inv=[0]*n
            for v in range(n): inv[pi[v]]=v
            orders[t]=[q[inv[w]] for w in range(n)]   # position of rep vertex w = position of C vertex inv[w]
            dq.append(t)
        pt=[orders[t][pi[v]] for v in range(n)]
        g2=pot(C,q,pt)
        if g2 is None: print('inconsistent',r,k,flush=True); bad+=1; continue
        ent['pkey'].append(p); ent['g1'].append(g1); ent['t'].append(t); ent['pi'].append(pi); ent['g2'].append(g2)
    data[r]=ent
print('bad',bad,'assigned',sum(o is not None for o in orders),flush=True)
json.dump(data,open(f'/tmp/coq3/ell/{name}_pdata.json','w'))
