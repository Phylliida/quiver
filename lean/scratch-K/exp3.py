import random, math, sys
exec(open(sys.argv[1]+'/exp1.py').read().split('random.seed(7)')[0])
random.seed(5); res=[]
srcs=[]
while len(srcs)<40:
    n=random.choice([5,7]); B=randskew(n,2)
    if rank(B)!=n-1: continue
    v=kvec(B)
    if v and strict(B,v): srcs.append((B,v))
worst=10**9
for B,v in srcs:
    n=len(B)
    for _ in range(5):
        T,w=B,v; L=0
        while L<40:
            asc=[k for k in range(n) if budget(T,w,k)>2*w[k]]
            # choose ascent with smallest increment (adversarial slow growth)
            k=min(asc,key=lambda k: budget(T,w,k)-2*w[k])
            w=transport(T,w,k); T=mutate(T,k); L+=1
        r=math.log2(sum(w))/L
        worst=min(worst,r)
print("min over runs of log2(sum w)/L after 40 slowest-ascent steps:",round(worst,3))
