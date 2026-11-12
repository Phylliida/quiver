"""Symbolic check (sympy, symbolic k) of the data in the proof of Theorem L."""
import sympy as sy
k = sy.Symbol('k', positive=True)
U = sy.Matrix([[1, -k - 2, k], [0, 1, -2], [0, 0, 1]])
c = -U.inv() * U.T
x = sy.Symbol('x')
f = sy.factor((x * sy.eye(3) - c).det())
print('charpoly', f)
r = 3 + 2 * sy.sqrt(2)
def left_eig(lmb):
    A = (c.T - lmb * sy.eye(3)).applyfunc(sy.simplify)
    ns = A.nullspace(simplify=True)
    assert len(ns) == 1
    v = ns[0]; v = (v / v[0]).applyfunc(sy.simplify)
    return v
lp = left_eig(r); lm = left_eig(1 / r)
print('l+ (l(e0)=1):', list(lp)); print('l- (l(e0)=1):', list(lm))
d = [0, 1, 1]
for name, l in (('+', lp), ('-', lm)):
    ratio = sy.simplify(l[1] / (l[1] + l[2]))
    print('l%s(e1)/l%s(delta) =' % (name, name), sy.nsimplify(sy.simplify(ratio)), '; l(e1) =', sy.simplify(l[1]), '; l(delta) =', sy.simplify(l[1] + l[2]))
# adjugate rows (solver normalisation): row 0 of adj(rho I - c) and rho^2 adj(rho^{-1} I - c)
Ap = (r * sy.eye(3) - c).adjugate().applyfunc(sy.simplify); Am = ((1 / r) * sy.eye(3) - c).adjugate().applyfunc(sy.simplify) * r ** 2
rowp = [sy.simplify(Ap[0, j]) for j in range(3)]; rowm = [sy.simplify(Am[0, j]) for j in range(3)]
print('adj row+ / l+ :', [sy.simplify(rowp[j] / lp[j]) for j in range(3)])
print('adj row- / l- :', [sy.simplify(rowm[j] / lm[j]) for j in range(3)])
# sign rule: x = U^{-T}(lam+ + lam-)^T ; chi_U(x,x) = x^T U x
ph = sy.Matrix([rowp[j] + rowm[j] for j in range(3)])
xx = U.T.inv() * ph
q = sy.simplify((xx.T * U * xx)[0, 0])
print('chi_U(x,x) before flip =', sy.factor(q), ' (negative => lam- flipped)')
for kv in (2, 10, 40):
    print('  k=%d: chi=%s' % (kv, sy.N(q.subs(k, kv))))
