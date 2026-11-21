from sympy import symbols, Matrix, eye, factor, expand, simplify
a, b, c, x = symbols('a b c x')
U = Matrix([[1, a, b], [0, 1, c], [0, 0, 1]])
C = -U.inv() * U.T
p = (x * eye(3) - C).det()
m = a**2 + b**2 + c**2 - a*b*c - 2
print('charpoly - (x+1)(x^2-mx+1) =', simplify(expand(p - (x + 1) * (x**2 - m * x + 1))))
A = U + U.T
print('detA + 2(m-2) =', simplify(expand(A.det() + 2 * (m - 2))))
