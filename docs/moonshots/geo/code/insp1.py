import sys, itertools
from load import load, mutate, Mx, acyclic_on
n=int(sys.argv[1]); paths=sys.argv[2:]
shown=0; same=0; tot=0
for (path, seed, Rdone, d, B, nd) in load(paths, n):
    if d==0 or d>Rdone-1: continue
    C=[k for k in range(n) if nd[k]==d-1]; S=[k for k in range(n) if nd[k]==d]
    vc=not acyclic_on(B,[v for v in range(n) if v not in C])
    ml=[k for k in range(n) if Mx(mutate(B,k))<Mx(B) and nd[k]==d]
    if vc or ml:
        tot+=1
        if vc and ml: same+=1
        if shown<6:
            shown+=1
            print('d',d,'B',B,'C',C,'S',S,'Mlower-same',ml,'vc',vc)
            for k in ml: print('   mu_%d ->'%k, mutate(B,k), 'M',Mx(mutate(B,k)))
print('tot',tot,'both',same)
