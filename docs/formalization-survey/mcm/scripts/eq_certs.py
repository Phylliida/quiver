import json, numpy as np, sys
pats=json.load(open(sys.argv[1])); Dn, Nn = int(sys.argv[2]), int(sys.argv[3])
T=np.array(pats['T126'],int)
def wit(Bm):
    A=2*np.eye(len(Bm))-Bm
    ev,V=np.linalg.eigh(A); v=np.abs(V[:,-1]); v=v/v.min(); rho=ev[-1]
    for scale in range(1,200000):
        w=np.round(v*scale).astype(int)
        if (w>=1).all() and all(Dn*(Bm@w)[b] <= -Nn*w[b] for b in range(len(Bm))):
            return rho,[int(x) for x in w]
    return rho,None
out={'pend':{},'pair':{}}
mins=[]
for a in range(10):
    B=np.zeros((11,11),int); B[:10,:10]=T; B[10,10]=2; B[a,10]=B[10,a]=-1
    rho,w=wit(B); out['pend'][a]=w; mins.append((rho-2,'pend',a,max(w) if w else None))
for a in range(10):
    for b in range(a+1,10):
        B=T.copy(); B[a,b]-=1; B[b,a]-=1
        rho,w=wit(B); out['pair']['%d_%d'%(a,b)]=w; mins.append((rho-2,'pair',a,b,max(w) if w else None))
mins.sort(); print(mins[:6]); print('maxentry',max(m[-1] for m in mins))
json.dump(out,open('eqcerts_%d_%d.json'%(Dn,Nn),'w'))
