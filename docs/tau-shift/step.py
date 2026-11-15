import random, sys
exec(open(sys.argv[2]).read().split("random.seed")[0])
random.seed(int(sys.argv[1]))
def cartan(B):
    n=len(B); return [[2 if a==b else -abs(B[a][b]) for b in range(n)] for a in range(n)]
def refl(S,i,c):
    n=len(c); s=sum(S[i][j]*c[j] for j in range(n)); return [c[j]-(s if j==i else 0) for j in range(n)]
bad=0; tot=0; exc=0
for trial in range(400):
    n=random.randint(3,5); B0=rand_quiver(n,2)
    srcs=[i for i in range(n) if all(B0[i][j]>=0 for j in range(n))]
    for i in srcs:
        B1,_=mutate_seed(i,B0,[[int(a==b) for b in range(n)] for a in range(n)])
        S=cartan(B0)
        for _ in range(8):
            ks=[random.randrange(n) for _ in range(random.randint(0,8))]
            Ba,Ca=seed(B0,[i]+ks); Bb,Cb=seed(B1,ks)
            assert Ba==Bb
            for a in range(n):
                c=[Cb[r][a] for r in range(n)]; tot+=1
                ei=[int(r==i) for r in range(n)]
                if c==ei or c==[-x for x in ei]: pred=[-x for x in c]; exc+=1
                else: pred=refl(S,i,c)
                got=[Ca[r][a] for r in range(n)]
                if pred!=got:
                    bad+=1
                    if bad<=3: print("FAIL",B0,i,ks,a,c,got,pred)
print("total",tot,"exceptions",exc,"failures",bad)
