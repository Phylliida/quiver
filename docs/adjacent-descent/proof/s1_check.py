from sympy import Matrix, symbols, factor, eye
x = symbols('x')
U = Matrix([[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]])
C = -U.inv() * U.T
print('charpoly:', factor((x*eye(5) - C).det()))
K = (C + eye(5)).nullspace()
print('ker(c+1):', [list(v) for v in K])
A = U + U.T
b = Matrix([1, -1, 1, 0, 0])
print('A(b,b)=', (b.T*A*b)[0], ' chi(b,e_j)=', list(b.T*U), ' chi(e_j,b)=', list((U*b).T))
print('signature of A: eigenvalues', [round(float(e), 4) for e in A.evalf().eigenvals()])
