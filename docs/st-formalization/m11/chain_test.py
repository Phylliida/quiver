import random, sys
from seeds import randB
random.seed(int(sys.argv[1]))
def cart(B0):
    n=len(B0); return [[2 if i==j else -abs(B0[i][j]) for j in range(n)] for i in range(n)]
def bil(S,x,y): return sum(x[i]*S[i][j]*y[j] for i in range(len(x)) for j in range(len(x)))
def refl(S,i,v):
    c=sum(S[i][j]*v[j] for j in range(len(v))); w=v[:]; w[i]-=c; return w
tested=0; bad=0; leftpos=0; rightpos=0
for t in range(3000):
    n=random.randint(2,5); S=cart(randB(n,(0,1,1,2,3)))
    roots=set()
    for _ in range(60):
        v=[0]*n; v[random.randrange(n)]=1
        for _ in range(random.randint(0,12)):
            v=refl(S,random.randrange(n),v)
        if all(x>=0 for x in v) and sum(v)<500: roots.add(tuple(v))
    R=list(roots)
    for x in R:
        for y in R:
            h=bil(S,x,y)
            if h>=3:
                tested+=1
                ys={0:list(x),1:list(y)}
                for m in range(1,25): ys[m+1]=[h*a-b for a,b in zip(ys[m],ys[m-1])]
                for m in range(0,-25,-1): ys[m-1]=[h*a-b for a,b in zip(ys[m],ys[m+1])]
                allpos=all(all(c>=0 for c in ys[m]) for m in ys)
                if allpos: bad+=1
print('pairs tested',tested,'bi-infinitely positive chains',bad)
