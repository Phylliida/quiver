import sys, json
sys.path.insert(0,'/tmp/coq3/ell')
from certlib import *
name=sys.argv[1]; NAME=name  # E6/E7/E8
reps=json.load(open(f'/tmp/coq3/ell/{name}.json'))
cert=json.load(open(f'/tmp/coq3/ell/{name}_cert.json'))
orders=cert['orders']
n=len(reps[0]); N=len(reps)
buckets={}
for i,B in enumerate(reps): buckets.setdefault(key(B),[]).append(i)
def findiso(C):
    G=graph(C)
    for idx in buckets.get(key(C),[]):
        GM=iso.DiGraphMatcher(G,graph(reps[idx]),edge_match=lambda a,b:a['w']==b['w'])
        if GM.is_isomorphic(): return idx,GM.mapping
    raise Exception('noiso')
data=[]
for r,B in enumerate(reps):
    ent={'C':B,'key':orders[r],'pkey':[],'g1':[],'t':[],'pi':[],'g2':[]}
    for k in range(n):
        p=find_linproper(B,orders[r],k); assert p is not None
        g1=pot(B,orders[r],p); assert g1 is not None
        C=mutate(B,k); q=moveLast(p,k)
        t,m=findiso(C); pi=[m[v] for v in range(n)]
        assert all(C[i][j]==reps[t][pi[i]][pi[j]] for i in range(n) for j in range(n))
        pt=[orders[t][pi[v]] for v in range(n)]
        g2=pot(C,q,pt); assert g2 is not None
        ent['pkey'].append(p); ent['g1'].append(g1); ent['t'].append(t); ent['pi'].append(pi); ent['g2'].append(g2)
    data.append(ent)
json.dump(data,open(f'/tmp/coq3/ell/{name}_data.json','w'))
print('data ok',N)
