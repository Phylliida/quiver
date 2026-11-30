import sys
exec(open(sys.argv[1]+'/exp1.py').read().split('random.seed(7)')[0])
B7=((0,-2,4,0,2,-2,-4),(2,0,-4,2,-4,-4,4),(-4,4,0,4,-4,-2,2),(0,-2,-4,0,2,4,2),(-2,4,4,-2,0,0,0),(2,4,2,-4,0,0,-4),(4,-4,-2,-2,0,4,0))
T=B7
for k in [0,3,1,5,2,6,4,0,2]: T=mutate(T,k)
T2=tuple(tuple(2*x for x in r) for r in T)
p=kvec(T2); S,w,L=descend(T2,p,sum(p)); print("L",L,"strict",strict(S,w),"S==2*B7?",S==tuple(tuple(2*x for x in r) for r in B7)); print(S)
