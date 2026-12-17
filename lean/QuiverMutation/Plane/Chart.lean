import QuiverMutation.Plane.WallGap
/-! A weak simple system. Heights may vanish on a face. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y : Fin n}

structure Chart (U : Mat n) (φ : Fin n → ℝ) where
  Q : Mat n
  skew : IsSkew Q
  up : UpperLabelled Q
  L : Mat n
  unit : IsUnit L.det
  gram : Lᵀ * companion Q * L = U
  input : ∀ i, IsRealRoot (cartan Q) (L *ᵥ simple i)
  ψ : Fin n → ℝ
  nn : ∀ i, 0 ≤ ψ i
  ev_eq : ∀ v, ev φ v = ev ψ (L *ᵥ v)

namespace Basis.Inv
lemma slot (b : Basis n) (i : Fin n) : ST.colMat b.slots *ᵥ simple (b.order.symm i) = b.X i := by
  simp [ST.colMat_mulVec_simple,Basis.slots]

lemma test {i : Fin n} (hb : b.Inv U) : ∃ T : Mat n, ∀ l,
    (T *ᵥ b.X l) (b.order.symm i) = if i = l then 1 else 0 := by
  obtain ⟨T,hT,_⟩ := hb.frame
  refine ⟨T,fun l => ?_⟩
  rw [←slot b l, mulVec_mulVec,mul_eq_one_comm.mp hT,one_mulVec]
  by_cases hi : i = l
  · subst l; simp [simple]
  · rw [if_neg hi, simple, Pi.single_eq_of_ne (b.order.symm.injective.ne hi)]

lemma independent (hb : b.Inv U) (ne : x ≠ y) {a d : ℤ}
    (e : a • b.X y + d • b.X x = 0) : d = 0 := by
  obtain ⟨T,hT⟩ := hb.test (i := x)
  have h := congrFun (congrArg (T *ᵥ ·) e) (b.order.symm x)
  simpa only [mulVec_add,mulVec_smul,mulVec_zero,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
    smul_eq_mul,hT,if_neg ne,if_true,mul_zero,mul_one,zero_add] using h
end Basis.Inv

namespace Chart
variable (C : Chart U φ)

lemma bilU (v w : Vec n) : bil U v w = bil (companion C.Q) (C.L *ᵥ v) (C.L *ᵥ w) := by
  rw [bil_mulVec_mulVec,C.gram]

lemma pair (v w : Vec n) : bil (cartan C.Q) (C.L *ᵥ v) (C.L *ᵥ w) = bil (U+Uᵀ) v w := by
  rw [cartan_eq_companion_add C.skew C.up,bil_add_symm,bil_add_symm,←C.bilU,←C.bilU]

lemma indep (hb : b.Inv U) (ne : x ≠ y) (a d : ℤ)
    (e : a • (C.L *ᵥ b.X y) + d • (C.L *ᵥ b.X x) = 0) : d = 0 := by
  rw [←mulVec_smul,←mulVec_smul,←mulVec_add] at e
  have h := congrArg (C.L⁻¹ *ᵥ ·) e
  dsimp only at h
  rw [mulVec_mulVec,nonsing_inv_mul _ C.unit,one_mulVec,mulVec_zero] at h
  exact hb.independent ne h

lemma roots (r : Reach U φ sg b) (i : Fin n) : IsRealRoot (cartan C.Q) (C.L *ᵥ b.X i) := by
  have hS := isCartanLike_cartan C.skew
  induction r generalizing i with
  | init =>
    simp only [start,orient,mulVec_smul]
    split
    · rw [neg_one_smul];exact (C.input i).neg hS
    · rw [one_smul];exact C.input i
  | @next b x y m _ adj _ _ ok _ ih =>
    have ne := adj_ne adj
    have hc : bil (cartan C.Q) (C.L *ᵥ b.X x) (C.L *ᵥ b.X y) = b.contact U x y := C.pair _ _
    by_cases ix : i = x
    · subst i; cases m with
      | sub => rw [sub_x ne];exact ih x
      | flip => rw [flip_x ne];exact ih x
      | jump k =>
        rw [jump_x ne,mulVec_sub,mulVec_smul,mulVec_sub]
        exact (kron_string hS (ih x) (ih y) (hc.trans ok.1) k).1
    by_cases iy : i = y
    · subst i
      have he := realRoot_reflect hS (ih x) (ih y)
      rw [reflMat_mulVec,hc] at he
      cases m with
      | sub => rw [sub_y,mulVec_sub,mulVec_smul];exact he
      | flip => rw [flip_y,mulVec_sub,mulVec_smul,←neg_sub];exact he.neg hS
      | jump k =>
        have hr := (kron_string hS (ih x) (ih y) (hc.trans ok.1) k).2.neg hS
        rw [jump_y ne,jump_x ne,mulVec_sub,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_sub]
        rw [add_smul,one_smul] at hr
        convert hr using 1;abel
    rw [same_other _ _ ix iy]; exact ih i

lemma positive (r : Reach U φ sg b) (i : Fin n) (h : 0 < heights φ b i) : Nonneg (C.L *ᵥ b.X i) :=
  nn_of_pos C.skew C.nn (C.roots r i) ((C.ev_eq _).symm ▸ h : 0 < ev C.ψ (C.L *ᵥ b.X i))

include C in
lemma strict (r : Reach U φ sg b) (ht : IsUnitri U) (ne : x ≠ y)
    (hx : 0 < heights φ b x) (hy : 0 < heights φ b y) (hc : 0 < b.contact U x y) :
    (b.contact U x y:ℝ) * heights φ b x * heights φ b y < heights φ b x ^2 + heights φ b y ^2 := by
  unfold heights at *
  rw [C.ev_eq] at hx hy
  have ct : bil (cartan C.Q) (C.L *ᵥ b.X x) (C.L *ᵥ b.X y) = b.contact U x y := C.pair _ _
  have h := wall_gap C.skew (C.roots r x) (C.roots r y) C.nn hx hy (ct.symm ▸ hc) (C.indep (r.inv ht) ne)
  rw [ct, ←C.ev_eq, ←C.ev_eq] at h; exact h

include C in
lemma gap (r : Reach U φ sg b) (ht : IsUnitri U) (ex : ExactHeight sg φ) (ne : x ≠ y)
    (hc : 0 < b.contact U x y) :
    (b.contact U x y:ℝ) * heights φ b x * heights φ b y ≤ heights φ b x ^2 + heights φ b y ^2 := by
  rcases (r.nn ex x).eq_or_lt with hx|hx
  · rw [←hx];nlinarith
  rcases (r.nn ex y).eq_or_lt with hy|hy
  · rw [←hy];nlinarith
  exact (C.strict r ht ne hx hy hc).le

end Chart
end QuiverMutation.Plane
