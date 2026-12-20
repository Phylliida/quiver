# Check of the two examples in P11-REGULAR "Two Hom comparisons in a common cluster": [M] = a[Y] + [K] + b[X] and the
# Euler matrix on ([X], [K], [Y]) is [[1,-b,0],[0,1,-a],[0,0,1]] (chi(x,y) = x^T E y, E = I - arrow matrix).
rows = [
  ({(0,1):2,(0,2):3,(0,3):2,(0,4):3,(2,1):2,(4,1):1,(4,3):2}, (0,0,0,1,2), (0,1,0,0,1), (0,1,2,0,0), (0,4,2,2,7), 3, 2),
  ({(0,1):3,(0,2):2,(0,3):2,(0,4):3,(1,2):2,(3,1):2,(3,2):3,(4,1):1}, (0,0,0,1,0), (0,0,0,0,1), (1,0,8,2,0), (1,0,8,24,3), 3, 22),
]
n = 5
for arrows, X, Y, K, M, a, b in rows:
    E = [[(1 if i == j else 0) - arrows.get((i, j), 0) for j in range(n)] for i in range(n)]
    chi = lambda x, y: sum(x[i]*E[i][j]*y[j] for i in range(n) for j in range(n))
    basis = [X, K, Y]
    G = [[chi(u, v) for v in basis] for u in basis]
    print('M = aY+K+bX:', tuple(a*y + k + b*x for x, y, k in zip(X, Y, K)) == M,
          ' Euler matrix:', G, ' expected:', [[1, -b, 0], [0, 1, -a], [0, 0, 1]], G == [[1, -b, 0], [0, 1, -a], [0, 0, 1]],
          ' chi(M,M) =', chi(M, M))
