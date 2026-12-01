import itertools, random
def mut(B,k):
    n=len(B); C=[r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else:
                C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
def perm(B,s):  # relabel: new[i][j] = B[s[i]][s[j]]
    n=len(B); return [[B[s[i]][s[j]] for j in range(n)] for i in range(n)]
def withrow(P,q):
    n=len(P); B=[P[i][:]+[-q[i]] for i in range(n)]; B.append(q[:]+[0]); return B
def run(P,q,word,s):
    B=withrow(P,q)
    for k in word: B=mut(B,k)
    s2=list(s)+[len(P)]; B=perm(B,s2)
    n=len(P); return [r[:n] for r in B[:n]], B[n][:n]
# (a) 3-vertex nonradical gadget: order a,b,c,j
P0=[[0,4,-2,2],[-4,0,2,-2],[2,-2,0,0],[-2,2,0,0]]
okA=True
for x in range(-6,7,2):
  for y in range(-6,7,2):
    P1,q1=run(P0,[-x,-x,2*x,y],[2,0,1,2],[1,0,2,3])
    okA &= (P1==P0 and q1==[x,x,-2*x,y+4*x])
print("(a) 3-vertex gadget cabc+(ab):", okA)
# (b) 8-vertex connected radical reflection
Z=[(-1,0),(1,2),(0,-1),(0,1),(1,3),(2,1),(-3,1),(0,-7)]
P=[[2*(Z[i][0]*Z[j][1]-Z[i][1]*Z[j][0]) for j in range(8)] for i in range(8)]
p=[2,2,-1,-5,-1,2,1,0]; r=[0,0,0,0,20,-19,-6,5]
rad=lambda v: [sum(v[i]*P[i][j] for i in range(8)) for j in range(8)]
print("(b) pP=0, rP=0, charges:", all(c==0 for c in rad(p)), all(c==0 for c in rad(r)), sum(p), sum(r))
okB=True
for x in range(-5,6):
  for y in range(-5,6):
    q=[2*(x*p[i]+y*r[i]) for i in range(8)]
    P1,q1=run(P,q,[2,0,1,3],[1,0,3,2,4,5,6,7])
    okB &= (P1==P and q1==[2*(-x*p[i]+y*r[i]) for i in range(8)])
print("(b) cabd+(ab)(cd) restores P and maps q -> 2(-xp+yr):", okB)
# (c) shared architecture, random instances in a 2-D symplectic space (det pairing)
def det(u,v): return u[0]*v[1]-u[1]*v[0]
okC=True
for trial in range(40):
  m=random.randint(2,5)
  while True:
    V=(random.randint(-3,3),random.randint(-3,3)); U=[(random.randint(-4,4),random.randint(-4,4)) for _ in range(m)]
    t=[det(u,V) for u in U]
    if all(ti>0 and ti%2==0 for ti in t): break
  cols=[tuple(-c for c in V)]  # c
  for i in range(m):
    cols += [tuple(-c for c in U[i]), (U[i][0]+t[i]*V[0],U[i][1]+t[i]*V[1]), V]
  s_=m-1+sum(t); cols.append((-s_*V[0],-s_*V[1]))
  n=len(cols); Pc=[[det(cols[i],cols[j]) for j in range(n)] for i in range(n)]
  assert all(sum(Pc[i][j] for j in range(n))==0 for i in range(n))
  for i in range(m):
    a,b,d=1+3*i,2+3*i,3+3*i
    B=Pc
    for k in [0,a,b,d]: B=mut(B,k)
    s=list(range(n)); s[a],s[b]=b,a; s[0],s[d]=d,0
    okC &= (perm(B,s)==Pc)
print("(c) shared c a_i b_i d_i + (a_i b_i)(c d_i) restores P (40 random instances):", okC)
