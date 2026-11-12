# Moonshot "classes": transport between candidate orders, one descent, polynomial selection
Started 2026-11-11 (late). Folder: docs/moonshots/classes; code in code/.

## Plan
(a) transport formula in vertex coordinates; test the hypothesis "vertex x of class lambda <-> +-c^{k(x)} e_x".
(b) one descent for all classes (Prop descent at any lambda in Lambda(B) if some class is a seed order).
(c) selection as a constraint problem on Pretzel potentials.
(d) prototype onedesc.py vs Cor 7.4 (tools/cmp_cls.decide_tp).

## Derivations so far (thinking, to verify numerically)
- Vertex coords: chi_O(e_x,e_y) = delta - [x<_O y] b_xy depends only on the acyclic orientation O = class of lambda.
  Wiggles = identity in vertex coords.
- Rotation / source->sink flip at x (x a source of O, O' = flipped): T_x = I + e_x b_x (row x of B), i.e.
  T_x(v) = v + (e_x^T B v) e_x: symplectic transvection for B, independent of O. Claim: T_x^T chi_O T_x = chi_O'.
  FN Prop 4.4 (cyclic shift congruence G = c(I+B_1^T)) is exactly this in position coordinates.
- Composite along flip sequence x_1..x_r: T = T_{x1}...T_{xr} = s_{x1}...s_{xr} D, D = diag((-1)^{k(x)}), s = simple
  reflections of chi_O. Full round (topological order): T = -c_O. So c_O = -prod_x (I + e_x b_x) (top. order).
- Hypothesis T_k e_x = +-c^{k(x)} e_x: true for n=2, expected FALSE for n>=3 (1 rotation: s_1 e_n vs c e_n).
- In an obtuse chamber Gamma (any order!), every real root W.e is sign-coherent in Gamma coords (Kac-Moody), so
  Certify reduces to: StOk(O_mu, eps) where eps = signs of roots c^m T_mu e_x; StOk(O,eps) <=> O = O_G (cut form,
  G = {eps=+}).
