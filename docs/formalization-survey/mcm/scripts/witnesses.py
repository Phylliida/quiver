import json, numpy as np, sys
pats=json.load(open(sys.argv[1])); D=int(sys.argv[2])  # condition D*(B w)_b <= -w_b
res={}
for name,B in pats.items():
    if name=='T126': continue
    Bm=np.array(B,int); A=2*np.eye(len(B))-Bm
    ev,V=np.linalg.eigh(A); v=np.abs(V[:,-1]); v=v/v.min()
    for scale in range(1,100000):
        w=np.round(v*scale).astype(int)
        if (w>=1).all() and all(D*(Bm@w)[b] <= -w[b] for b in range(len(B))):
            res[name]=[int(x) for x in w]; break
    print(name, res.get(name))
json.dump(res,open('witnesses_%d.json'%D,'w'))
