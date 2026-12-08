import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qutil import *
def Dq(m,c):
    n=m+2; B=[[0]*n for _ in range(n)]
    def ar(a,b): B[a][b]+=1; B[b][a]-=1
    P=lambda i: i+2
    for i in range(m-1):
        if i==c or (i-(c+1))%2==0: ar(P(i),P(i+1))
        else: ar(P(i+1),P(i))
    ar(0,P(c)); ar(1,P(c)); ar(P(c+1),0); ar(P(c+1),1)
    return B
def gen_fwd(u,c):  # generic consecutive orientation: P(u)->P(u+1) iff u ≡ c+1
    return (u-(c+1))%2==0
def chain_fwd(u,c): # skip edge: P(u)->P(u+2) iff u ≡ c
    return (u-c)%2==0
def Slide(m,c,t):   # t in [-1, c-1]
    n=m+2; B=[[0]*n for _ in range(n)]
    def ar(a,b): B[a][b]+=1; B[b][a]-=1
    P=lambda i: i+2
    def cons(u,fwd): ar(P(u),P(u+1)) if fwd else ar(P(u+1),P(u))
    def skip(u,fwd): ar(P(u),P(u+2)) if fwd else ar(P(u+2),P(u))
    ar(P(c),0); ar(P(c),1)                                  # A1
    for u in range(0,t): cons(u,gen_fwd(u,c))               # A2: u<=t-1
    for u in range(c+1,m-1): cons(u,gen_fwd(u,c))           # A3
    if t>=0: cons(t, not gen_fwd(t,c))                      # A4
    cons(t+1, gen_fwd(t+1,c))                               # A5
    if t>=0: skip(t, not chain_fwd(t,c))                    # A6
    for u in range(t+1,c): skip(u, chain_fwd(u,c))          # A7: u in [t+1, c-1]
    return B
bad=0; tot=0
for m in range(2,16):
    for c in range(0,m-1):
        tot+=1
        if mutate(Dq(m,c),c+2)!=Slide(m,c,c-1): bad+=1; print('step0 fail',m,c)
        for t in range(c-1,-1,-1):
            tot+=1
            if mutate(Slide(m,c,t),t+2)!=Slide(m,c,t-1): bad+=1; print('step fail',m,c,t)
        F=Slide(m,c,-1)
        if not is_acyclic(F)[0]: print('final not acyclic',m,c)
print('checks',tot,'failures',bad)

# ---- the D_n divide quivers (generators.D_divides) are the Lean families dq m c / dtails n ----
from generators import D_divides, A_divides
def odl(n,f,g,x,y):
    if y==x+1 and y+2<=n: return 1 if f(x) else -1
    if x==y+1 and x+2<=n: return -1 if f(y) else 1
    if x+3==n and y+1==n: return 1 if g else -1
    if y+3==n and x+1==n: return -1 if g else 1
    return 0
def dtails(n):
    f=lambda i: ((i+n)%2==0) and (i+4<=n)
    return [[odl(n,f,False,x,y) for y in range(n)] for x in range(n)]
def pathAlt(n):
    B=[[0]*n for _ in range(n)]
    for i in range(n-1):
        v=1 if i%2==0 else -1
        B[i][i+1]=v; B[i+1][i]=-v
    return B
bad=0
for n in range(4,15):
    m=n-2
    for nm,D in D_divides(n):
        ok=any(isomorphism(Dq(m,c),D.B) or isomorphism(neg(Dq(m,c)),D.B) for c in range(m-1)) or \
           isomorphism(dtails(n),D.B) or isomorphism(neg(dtails(n)),D.B)
        if not ok: bad+=1; print('D divide not matched', nm)
for n in range(1,15):
    for nm,D in A_divides(n):
        if not (isomorphism(pathAlt(n),D.B) or isomorphism(neg(pathAlt(n)),D.B)): bad+=1; print('A divide not matched', nm)
print('divide identifications: failures', bad)
