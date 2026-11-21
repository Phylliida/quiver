from sympy import Matrix, eye, symbols, factor
x = symbols('x')
def check(U, idx, name):
    U = Matrix(U); n = U.shape[0]
    C = -U.inv() * U.T
    print(name, 'charpoly', factor((x * eye(n) - C).det()))
    G = U.extract(idx, idx)                 # chi-Gram of the block basis e_idx (upper unitriangular)
    A = G + G.T
    CM = -G.inv() * G.T
    I = eye(len(idx)) - CM                   # = G^{-1} A
    print('  A_M =', A.tolist(), ' rank', A.rank())
    print('  (1-c_M) in block coords =', I.tolist())
    # image vectors in Z^n
    imgs = []
    for j in range(len(idx)):
        v = [0] * n
        for t, i in enumerate(idx): v[i] = I[t, j]
        imgs.append(Matrix(v))
    print('  image columns in Z^n:', [list(v) for v in imgs])
    # V00: kernel of c+1 (the non-rho factor here) ; test membership
    K = (C + eye(n)).nullspace()
    print('  ker(c+1) =', [list(k) for k in K])
check([[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]], [0, 1, 2], 'S1')
B = Matrix([[0,2,-2,-4,2],[-2,0,2,0,-5],[2,-2,0,4,3],[4,0,-4,0,-4],[-2,5,-3,4,0]])
U = eye(5)
for i in range(5):
    for j in range(i + 1, 5): U[i, j] = -B[i, j]
check(U.tolist(), [0, 1, 2], 'orchestrator')
