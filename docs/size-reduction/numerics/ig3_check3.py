# improved-gadget-3.txt lines 2658-3147: nonuniform flat register; flat principal orbit size.
def mut(B,k):
    n=len(B); C=[r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else: C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
P=[[0,2,-2,-2,0],[-2,0,2,2,0],[2,-2,0,2,-2],[2,-2,-2,0,2],[0,0,2,-2,0]]
v=[2,2,1,1,1]
print("Pv=0:", all(sum(P[i][j]*v[j] for j in range(5))==0 for i in range(5)))
S=[sum(max(P[k][j],0)*v[j] for j in range(5)) for k in range(5)]
print("budgets:", S, " flat:", [k+1 for k in range(5) if S[k]==2*v[k]])
B=[P[i][:]+[-q] for i,q in enumerate([2,0,-2,-2,0])]; B.append([2,0,-2,-2,0,0])
ok=True
for t in range(1,30):
    for k in (0,1): B=mut(B,k)
    ok &= [r[:5] for r in B[:5]]==P and B[5][:5]==[2+4*t,-4*t,-2,-2,0]
print("word 12 repeated: P restored, q_t = (2+4t,-4t,-2,-2,0) for t<30:", ok)
# flat principal orbit (labelled), kernel vector fixed
seen={tuple(map(tuple,P))}; todo=[P]
while todo:
    X=todo.pop()
    for k in range(5):
        if sum(max(X[k][j],0)*v[j] for j in range(5))==2*v[k]:
            Y=mut(X,k); t=tuple(map(tuple,Y))
            if t not in seen: seen.add(t); todo.append(Y)
print("flat labelled principal orbit size:", len(seen))
