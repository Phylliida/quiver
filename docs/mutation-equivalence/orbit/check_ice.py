"""Small exact checks for ICE.md. No approximate comparisons, no group oracle."""
from itertools import product, combinations
from random import Random

E = (1,)*4 + (-1,)*4
u = (1,1,-1,-1)*2
h = (1017,985,1003,999,1009,993,1015,987)
D = range(8)
one = (1,)*8

def dot(a,b,d=one):
    return sum(x*y*z for x,y,z in zip(a,b,d))

def checks():
    assert dot(h,h,E)==dot(h,u,E)==dot(u,u,E)==0
    assert dot(one,h,E)==dot(one,u,E)==dot(h,u)==0
    assert dot(u,u)==8 and all((a-b)%4==0 for a,b in zip(h,u))
    sums = [sum(E[a]*h[a]**2 for a in D if s[a]) for s in product((0,1),repeat=8) if 0<sum(s)<8]
    assert len(sums)==254 and 0 not in sums
    print('Proper square sums: 254 checked, min abs =',min(map(abs,sums)))

def setup(A):
    m=len(A); n=8*m
    assert all(A[i][i]==2 for i in range(m))
    assert all(A[i][j]%16==2 and A[i][j]==A[j][i] for i in range(m) for j in range(m))
    H=max(h); C=32*(H+1); V=max(abs(x) for row in A for x in row)
    c={(i,j):t*(V+1) for t,(i,j) in enumerate(combinations(range(m),2))}
    K=(1+2*max(c.values()))*H**2+V
    L=2*(C*C*(H*H+K)*4+(8*K*(H+1)+C*(H*H+K))*20000*H+2*K)
    def cell(x,y):
        if x>=y: return -cell(y,x) if x>y else 0
        i,a=divmod(x,8); j,b=divmod(y,8)
        if i==j: return 0
        num=(4*L+2+8*c[i,j])*h[a]*h[b]-A[i][j]*u[a]*u[b]
        assert num>0 and num%8==0
        return E[a]*E[b]*(num//4)
    return [[cell(x,y) for y in range(n)] for x in range(n)]

def extend(P,x):
    q=[z*c for z in x for c in u]
    return [r+[-a] for a,r in zip(q,P)]+[q+[0]]

def mut(b,k):
    out=[row.copy() for row in b]
    for i,x in enumerate(b[k]):
        out[k][i]=-x; out[i][k]=x
        if x>0:
            for j,y in enumerate(b[k]):
                if y<0:
                    out[i][j]+=x*y;out[j][i]-=x*y
    return out

def fire(b,S):
    for k in S: b=mut(b,k)
    return b

def groups(B):
    d={}
    for i,row in enumerate(B):
        key=tuple(j for j,a in enumerate(row) if not a)
        d.setdefault(key,[]).append(i)
    assert all(list(k)==v for k,v in d.items())
    return list(d)

def later(P,k):
    # All non-apex packets are homogeneous; all other mutations are
    # entrywise nondecreasing, strictly so on each affected pair.
    for g in groups(P):
        if k in g:continue
        for t in g:
            assert all(x*y>=0 for x,y in zip(P[g[0]],P[t]))
        r=P[g[0]]
        assert min(r)<0<max(r)
        for i,x in enumerate(r):
            if x<0:
                for j,y in enumerate(r):
                    if y>0: assert 2*P[i][j] > x*y

if __name__=='__main__':
    checks()
    # Arbitrary A in the congruence family; no group assumptions needed.
    A=[[2,-14,18],[-14,2,66],[18,66,2]]
    P=setup(A); rng=Random(0); x=[2,0,-6]; B=extend(P,x)
    for _ in range(100):
        i=rng.randrange(3); g=range(8*i,8*i+8)
        B=fire(B,g); x=[z-x[i]*a for z,a in zip(x,A[i])]
        assert B[-1]==[z*c for z in x for c in u]+[0]
        assert all(abs(a)==abs(b) for row,r in zip(B,P) for a,b in zip(row,r))
    print('Whole block moves: 100 checked')
    count=0
    for i in range(3):
        for mask in range(1,255):
            s=[8*i+j for j in D if mask>>j&1]; q=fire(P,s)
            assert len(groups(q))==5
            later(q,s[0]);count+=1
    print('First partial blocks: all',count,'checked')
    cnt=0
    for _ in range(40):
        q=fire(P,[0,3,5]); k=0
        for r in range(7):
            g=rng.choice([p for p in groups(q) if k not in p])
            s=rng.sample(g,rng.randint(1,len(g))); k=s[0]
            q2=fire(q,s); assert len(groups(q2))>=len(groups(q))
            assert sum(abs(x) for row in q2 for x in row)>sum(abs(x) for row in q for x in row)
            q=q2; later(q,k);cnt+=1
    print('Random later packet moves:',cnt,'checked')
