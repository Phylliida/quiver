# Checks for improved-gadget-3.txt lines 1774-2657 (exact integer mutation).
def mut(B,k):
    n=len(B); C=[r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else: C[i][j]=B[i][j]+max(B[i][k],0)*max(B[k][j],0)-max(-B[i][k],0)*max(-B[k][j],0)
    return C
def perm(B,s): return [[B[s[i]][s[j]] for j in range(len(B))] for i in range(len(B))]
def withrow(P,q):
    n=len(P); B=[P[i][:]+[-q[i]] for i in range(n)]; B.append(q[:]+[0]); return B
def run(P,q,word,s):
    B=withrow(P,q)
    for k in word: B=mut(B,k)
    B=perm(B,list(s)+[len(P)]); n=len(P); return [r[:n] for r in B[:n]], B[n][:n]
R=range(-6,7)
# (1) 5-vertex three-vertex reflection with charge change: cabc + (ab)
P5=[[0,16,-4,4,-16],[-16,0,4,-4,16],[4,-4,0,0,0],[-4,4,0,0,0],[16,-16,0,0,0]]
ok=all(run(P5,[-14*x,-14*x,8*x,2*y,2*z],[2,0,1,2],[1,0,2,3,4])==(P5,[14*x,14*x,-8*x,2*y+16*x,2*z]) for x in R for y in R for z in (-3,0,5))
print("(1) 5-vertex cabc+(ab): (x,y,z)->(-x,y+8x,z):", ok, "P1=0:", all(sum(r)==0 for r in P5))
# (2) Markov register: A=31, B=32 (1-based) implement shears on Phi
PM=[[0,2,-2],[-2,0,2],[2,-2,0]]
Phi=lambda u,v:[2*(abs(v)-abs(u+v)),2*(abs(u+v)-abs(u)),2*(abs(u)-abs(v))]
okA=all(run(PM,Phi(u,v),[2,0],[0,1,2])==(PM,Phi(u-2*v,v)) for u in R for v in R)
okB=all(run(PM,Phi(u,v),[2,1],[0,1,2])==(PM,Phi(u,v-2*u)) for u in R for v in R)
inj=all((Phi(u,v)==Phi(a,b))==((a,b) in ((u,v),(-u,-v))) for u in R for v in R for a in R for b in R)
print("(2) Markov register A, B shears:", okA, okB, " Phi injective up to sign:", inj)
# (3) two-vertex nonlocal reflection on the weight-2 4-cycle: mutate 1,3 then swap
P4=[[0,2,0,-2],[-2,0,2,0],[0,-2,0,2],[2,0,-2,0]]
ok3=all(run(P4,[x,y,x,-2*x-y],[0,2],[2,1,0,3])==(P4,[-x,y+2*x,-x,-y]) for x in R for y in R)
print("(3) 4-cycle flat reflection (x,y)->(-x,y+2x):", ok3)
# (4) universal lock: H k = 0, k.r_f = 2 lambda_f
H=[[0,4,0,-4],[-4,0,4,0],[0,-4,0,4],[4,0,-4,0]]; k=[1,0,1,0]
print("(4) lock: H1=0", all(sum(r)==0 for r in H), " Hk=0", all(sum(H[i][j]*k[j] for j in range(4))==0 for i in range(4)), " k.(1,-1,1,-1)=", sum(a*b for a,b in zip(k,[1,-1,1,-1])))
