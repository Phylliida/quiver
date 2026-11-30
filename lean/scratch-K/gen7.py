import random, sys
sys.path.insert(0, sys.argv[1])
exec(open(sys.argv[1]+'/exp1.py').read().split('random.seed(7)')[0])
random.seed(11)
while True:
    B=randskew(7,2)
    if rank(B)!=6: continue
    v=kvec(B)
    if v and strict(B,v): break
T=B
for k in [0,3,1,5,2,6,4,0,2]: T=mutate(T,k)
fmt=lambda M: "!![" + "; ".join(", ".join(str(x) for x in r) for r in M) + "]"
print(fmt(B)); print(fmt(T)); print(v, kvec(T))
