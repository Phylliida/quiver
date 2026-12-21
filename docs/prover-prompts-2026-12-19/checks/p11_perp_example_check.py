# Check of the example in P11-REGULAR "Passing to a smaller hereditary category": root arrows 03(2), 04(3), 12, 14, 24,
# 31; X = S_2; path Y -> C -> B -> Z in the left perpendicular category of X with Z = A - X = (3,0,0,6,1).
n = 5
arrows = {(0, 3): 2, (0, 4): 3, (1, 2): 1, (1, 4): 1, (2, 4): 1, (3, 1): 1}
E = [[(1 if i == j else 0) - arrows.get((i, j), 0) for j in range(n)] for i in range(n)]
chi = lambda u, v: sum(u[i] * E[i][j] * v[j] for i in range(n) for j in range(n))
X = (0, 0, 1, 0, 0); A = (3, 0, 1, 6, 1)
Z = tuple(a - x for a, x in zip(A, X))
mods = {'Y': (0, 1, 1, 0, 0), 'C': (0, 1, 1, 1, 0), 'B': (0, 0, 0, 1, 0), 'Z': Z}
if __name__ == '__main__':
    print('Z =', Z)
    for k, v in mods.items():
        print(k, v, 'chi(X,-) =', chi(X, v), ' chi(-,X) =', chi(v, X), ' chi(v,v) =', chi(v, v))
    print('chi(X,A) =', chi(X, A), ' chi(A,X) =', chi(A, X))
