"""Exact finite checks for the v5.2 examples, independent of the solvers.

Run with python3 -I -B check_examples.py (assertions enabled).
The finite distance checks are not the proof for all m in Section 9.
"""
from collections import deque


def trans(M):
    return [list(col) for col in zip(*M)]


def mul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def plus(A, B, r=1):
    return [[a+r*b for a,b in zip(x,y)] for x,y in zip(A,B)]


def scaled(A, r):
    return [[r*a for a in row] for row in A]


def minor(A, i, j):
    return [row[:j]+row[j+1:] for row in A[:i]+A[i+1:]]


def det(A):
    if not A:
        return 1
    return sum((-1)**j * x * det(minor(A, 0, j)) for j, x in enumerate(A[0]))


def adj(A):
    n = len(A)
    return [[(-1)**(i+j)*det(minor(A,j,i)) for j in range(n)] for i in range(n)]


def mm(A, column):
    return [row[0] for row in mul(A, trans([column]))]


def congruence(A, B):
    return mul(trans(B), mul(A,B))


def mutate(B, k):
    def pos(x): return max(x, 0)
    def entry(i, j):
        if k in (i,j):
            return -B[i][j]
        x, y = B[i][k], B[k][j]
        return B[i][j]+pos(x)*pos(y)-pos(-x)*pos(-y)
    return [[entry(i,j) for j in range(len(B))] for i in range(len(B))]


def pivot():
    E = [[1,-2],[0,1]]
    L = [[2,-1],[1,0]]
    assert det(L) == 1 and congruence(E,L) == E
    B = [[0,0,1,1],[0,0,-1,1],[-1,1,0,-1],[-1,-1,1,0]]
    S = [[2,0,-1,-1],[0,2,-1,1],[-1,-1,2,-1],[-1,1,-1,2]]
    assert [det([r[:k] for r in S[:k]]) for k in range(1,5)] == [2,4,4,0]
    assert det(minor(S,2,2)) == 4
    assert B[2][:2] == [-1,1]
    C = mutate(B,1)
    assert C[3][:3] == [-1,1,0]
    assert mutate(C,1) == B and B[3][:3] == [-1,-1,1]
    assert [B[2][j] for j in (0,1,3)] == [-1,1,-1]
    assert [C[2][j] for j in (0,1,3)] == [-1,-1,0]
    order = [0,3,1,2]
    assert all(C[i][j]>=0 for k,i in enumerate(order) for j in order[k+1:])
    print('Two-arrow basis and semidefinite pivot: passed')


def triangle():
    U = [[1,-12,10],[0,1,-2],[0,0,1]]
    # At four integers verify identities of polynomials of degree <=3.
    for t in range(4):
        M = [[1+t,-12,-10*t],[-12*t,1+t,2*t],[-10,2,1+t]]
        assert det(M) == (t+1)*(t*t-6*t+1)
        z = [row[0] for row in adj(M)]
        assert z == [(1-t)**2,12*t*t-8*t,10-14*t]
    J = [[1,0,0],[0,1,0],[0,0,-1]]
    S = [[2,-12,-10],[-12,2,2],[-10,2,2]]
    B = plus(trans(U),U,-1)
    assert plus(congruence(S,J),B,-1) == scaled(U,2)
    # Interpolate degree <=2, reduce modulo t^2-6t+1.
    def K(t): return scaled(congruence(adj(plus(U,trans(U),t)), U),-1)
    a,b,c = K(0),K(1),K(-1)
    twice_q = plus(plus(b,c),a,-2)
    twice_l = plus(b,c,-1)
    constant = plus(scaled(a,2),twice_q,-1)
    linear = plus(twice_l,twice_q,6)
    A = [[v[0] for v in constant],[v[0] for v in linear]]
    F = [[-x for x in v[0]] for v in (constant,linear)]
    assert A == [[0,24,-20],[-8,-32,28]]
    assert F == [[0,24,-20],[8,-112,92]]
    # Work with twice the height coefficients to avoid fractions.
    columns = [[1,0,0],[-12,-1,0],[-10,0,1]]
    y,x = columns[1:]
    d = [u-v for u,v in zip(y,x)]
    assert mm(plus(A,F),x) == [-40,120] and mm(plus(A,F),y) == [-48,144]
    assert mm(F,x) == [-20,12] and mm(F,y) == [-24,16]
    assert mm(F,[5*v-u for v,u in zip(d,x)]) == [0,8]
    X = [u-4*v for u,v in zip(x,d)]
    Y = [v-u for u,v in zip(X,d)]
    P = trans([X,Y,columns[0]])
    assert P == [[-2,0,1],[4,-5,0],[5,-6,0]] and abs(det(P)) == 1
    assert congruence(U,P) == [[1,-2,-2],[0,1,0],[0,0,1]]
    print('Triangle: pencil, cofactor, signs, heights, quotient and endpoint passed')


def rejection():
    U = [[1,-2,-2,2],[0,1,-1,-2],[0,0,1,0],[0,0,0,1]]
    for t in range(5):
        assert det(plus(U, trans(U), t)) == (t-1)**2*(t*t-7*t+1)
    c = scaled(mul(adj(U),trans(U)),-1)
    # lambda = a*r+b, r^2=7r-1.
    a,b = [16,23,-11,-10],[-2,-4,1,2]
    assert mul([a,b],c) == [[7*i+j for i,j in zip(a,b)],[-i for i in a]]
    signs = [1,1,-1,-1]
    assert all((i+j)*s>0 and i*s>0 for i,j,s in zip(a,b,signs))
    assert all(U[i][j]<=0 for i in range(4) for j in range(i+1,4) if signs[i]==signs[j])
    G = plus(U,trans(U))
    assert det(minor(G,3,3)) < 0
    def refl(x,y):
        contact = mul([x],mul(G,trans([y])))[0][0]
        return [j-contact*i for i,j in zip(x,y)]
    e = [1,0,0,0]
    x = refl(e,[0,0,0,1]); y = refl(e,[0,-1,0,0])
    assert mul([x],mul(G,trans([y]))) == [[2]]
    z = [-v for v in refl(x,refl(y,x))]
    assert z == [2,-2,0,-3] and mm(G,z) == mm(G,e)
    print('Rank four: polynomial, eigenrow, passing signs, indefiniteness and radical passed')


def distance(m):
    # Exhaust all shorter paths up to symmetry, using the three-entry mutation rule.
    start = (2,2*m,2*m+2)
    todo = deque([(start,0)])
    seen = {start}
    while todo:
        v,d = todo.popleft()
        for i,x in enumerate(v):
            a,b = v[:i]+v[i+1:]
            if a*b<=x: return d+1
            w = tuple(sorted((a,b,a*b-x)))
            if w not in seen:
                seen.add(w); todo.append((w,d+1))


if __name__ == '__main__':
    if not __debug__: raise SystemExit('Run without -O')
    pivot(); triangle(); rejection()
    assert all(distance(m)==m for m in range(1,11))
    print('Shortest path spot checks: m=1 through 10 passed')
