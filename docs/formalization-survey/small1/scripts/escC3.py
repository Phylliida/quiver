import sys
sys.argv=['x','-1']
exec(open('/tmp/small1/escC.py').read())
B=[r[:16] for r in rows[:16]]
C=[[1 if i==j else 0 for j in range(n)] for i in range(n)]
prev=0; first=None; mono=True; green=True
for t in range(200):
    flat=[abs(x) for r in C for x in r]
    mn=min(flat)
    if mn>0 and first is None: first=t
    if first is not None and mn<prev: mono=False; print('drop at',t)
    prev=mn
    k=t%16
    if any(C[u][k]<0 for u in range(n)): green=False; print('red mutation at',t)
    B,C=mut(B,C,k)
print('first t with no zero entry',first,'min nondecreasing after',mono,'all green',green)
