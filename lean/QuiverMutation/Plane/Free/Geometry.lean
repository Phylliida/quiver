import QuiverMutation.Plane.Free.Pass
import QuiverMutation.Plane.Free.Trial
/-! ## Reduction to root-system statements

The remaining geometric questions concern a connected indefinite acyclic
system itself. No selection, oracle, trial or reachability hypotheses occur
in `Bounds` and `Periods`. -/
namespace QuiverMutation.Plane.Free
open Matrix ST DyadicDescent Projected
variable {n : ℕ} {U Q L : Mat n} {sd : SpectralData Q} {a : Fin n}

noncomputable def massK (sd : SpectralData Q) (v : Vec n) :=
  -residue sd * ev (pF sd) v * ev (qF sd) v

def Period (sd : SpectralData Q) (u : ℝ) (v : Vec n) :=
  ev (pF sd) v * ev (qF sd) v > 0 ∧
  u * |ev (qF sd) v| ≤ sd.ρ * |ev (pF sd) v| ∧
  |ev (pF sd) v| < sd.ρ * (u * |ev (qF sd) v|)

structure Bounds (sd : SpectralData Q) : Prop where
  root : ∀ v, IsRealRoot (cartan Q) v →
    tau n sd.ρ ^ 2 ≤ |massK sd v| ∧ -(1+sd.ρ)^(n-1) ≤ massK sd v
  diff : ∀ v w, IsRealRoot (cartan Q) v → IsRealRoot (cartan Q) w → v ≠ w →
    bil (cartan Q) v w = 2 → tau n sd.ρ ^ 2 ≤ massK sd (w-v)

def Periods (sd : SpectralData Q) := ∀ u, 0 < u → ∀ v w : Vec n,
    IsRealRoot (cartan Q) v → IsRealRoot (cartan Q) w →
    (∀ a d : ℤ, a • v + d • w = 0 → d = 0) → Period sd u v → Period sd u w →
    ∀ a d : ℤ, a ≠ 0 → d ≠ 0 → IsRealRoot (cartan Q) (a • v + d • w) →
    ¬Period sd u (a • v + d • w)

def RealGeometry : Prop := ∀ {n : ℕ} {Q : Mat n}, Base Q → ∀ sd : SpectralData Q,
    Bounds sd ∧ Periods sd

lemma pair_hidden (hq : Base Q) (hg : Lᵀ * companion Q * L = U) (v w : Vec n) :
    bil (cartan Q) (L *ᵥ v) (L *ᵥ w) = bil (U+Uᵀ) v w := by
  rw [cartan_eq_companion_add hq.sk hq.up,bil_add_symm,bil_add_symm,bil_mulVec_mulVec,
    bil_mulVec_mulVec,hg]

lemma hidden_root {b : Basis n} {φ : Fin n → ℝ} {sg : Query n} (hq : Base Q)
    (tr : IsTransport Q U L) (r : Reach U φ sg b) (i : Fin n) : IsRealRoot (cartan Q) (L *ᵥ b.X i) := by
  have hS := isCartanLike_cartan hq.sk
  induction r generalizing i with
  | init =>
    simp only [start,orient,mulVec_smul]
    split
    · rw [neg_one_smul];exact (tr.2.1 i).neg hS
    · rw [one_smul];exact tr.2.1 i
  | @next b x y m _ adj _ _ ok _ ih =>
    have ne := adj_ne adj
    have hc : bil (cartan Q) (L *ᵥ b.X x) (L *ᵥ b.X y) = b.contact U x y := pair_hidden hq tr.1 _ _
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

lemma hidden_indep {b : Basis n} (_hq : Base Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (inv : b.Inv U) {x y} (ne : x ≠ y) (a d : ℤ)
    (eq : a • (L *ᵥ b.X x) + d • (L *ᵥ b.X y) = 0) : d = 0 := by
  have det := det_isUnit_of_gram (companion_isUnitri Q) ht tr.1
  rw [←mulVec_smul,←mulVec_smul,←mulVec_add] at eq
  have h := congrArg (L⁻¹ *ᵥ ·) eq
  dsimp only at h
  rw [mulVec_mulVec,nonsing_inv_mul _ det,one_mulVec,mulVec_zero] at h
  exact inv.independent ne.symm h

/-- The two resolved projection coordinates, not just their sum. -/
lemma coords (hq : Base Q) (sd : SpectralData Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (a : Fin n) (v : Vec n) :
    let k := kernelAt U sd.ρ a a
    let σ := if SignType.sign k = -1 then (-1:ℝ) else 1
    let pt := (actual U a).pt sd.ρ v
    pt.a = -residue sd * ev (pF sd) (L *ᵥ v) * ev (qF sd) (L *ᵥ simple a) ∧
    pt.f = σ * (-residue sd * ev (pF sd) (L *ᵥ simple a) * ev (qF sd) (L *ᵥ v)) := by
  intro k σ pt
  have h := transported_root hq.sk hq.up sd tr.1 ht
  have ker := kernel_transport hq.sk hq.up hq.co hq.wi sd tr.1 ht
  have ax (i : Fin n) : LP.eval sd.ρ ((actual U a).A i) = kernelAt U sd.ρ i a := eval_kernelPoly ..
  have fx (i : Fin n) : LP.eval sd.ρ ((actual U a).F i) = σ * kernelAt U sd.ρ a i := by
    simp only [actual,forms,h.exact,Dyadic.lp_eval_scale,eval_kernelPoly,σ,k];split <;>simp
  constructor
  · change LP.eval sd.ρ (atVec (actual U a).A v) = _
    rw [eval_atVec,ev_eq_sum_simple,mulVec_eq_sum_simple L v,ev_sum_smul,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _;rw [ax,ker];ring
  · change LP.eval sd.ρ (atVec (actual U a).F v) = _
    rw [eval_atVec,ev_eq_sum_simple,mulVec_eq_sum_simple L v,ev_sum_smul,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;rw [fx,ker];ring

lemma mass_eq (hq : Base Q) (sd : SpectralData Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (a : Fin n) (v : Vec n) :
    let pt := (actual U a).pt sd.ρ v
    pt.a * pt.f = LP.eval sd.ρ (actual U a).q * massK sd (L *ᵥ v) := by
  intro pt
  have hr := transported_root hq.sk hq.up sd tr.1 ht
  obtain ⟨h1,h2⟩ := coords hq sd ht tr a v
  unfold pt
  simp only [h1,h2,hr.anchor,sign_eq_neg_one_iff,massK]
  have ker := kernel_transport hq.sk hq.up hq.co hq.wi sd tr.1 ht a a
  split
  · rename_i lt;rw [abs_of_neg lt,ker];ring
  · rename_i lt;rw [abs_of_nonneg (not_lt.mp lt),ker];ring

lemma period_eq (hq : Base Q) (sd : SpectralData Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (a : Fin n) : ∃ u, 0 < u ∧ ∀ v, ((actual U a).pt sd.ρ v).central sd.ρ ↔ Period sd u (L *ᵥ v) := by
  have hr := transported_root hq.sk hq.up sd tr.1 ht
  have c := residue_pos hq.sk hq.up hq.co hq.wi sd
  obtain ⟨ap,bp⟩ := pq_ne_zero hq.sk hq.up hq.co hq.wi sd (tr.2.1 a)
  let u := |ev (pF sd) (L *ᵥ simple a)| / |ev (qF sd) (L *ᵥ simple a)|
  have A := abs_pos.mpr ap
  have B := abs_pos.mpr bp
  have scale : 0 < residue sd * |ev (qF sd) (L *ᵥ simple a)| := mul_pos c B
  have anc : 0 < LP.eval sd.ρ (actual U a).q := by
    rw [hr.anchor,kernel_transport hq.sk hq.up hq.co hq.wi sd tr.1 ht,abs_pos]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c.ne') ap) bp
  refine ⟨u,div_pos A B,fun v => ?_⟩
  have hu : u * |ev (qF sd) (L *ᵥ simple a)| = |ev (pF sd) (L *ᵥ simple a)| := div_mul_cancel₀ _ B.ne'
  obtain ⟨h1,h2⟩ := coords hq sd ht tr a v
  let p := (actual U a).pt sd.ρ v
  have ea : |p.a| = (residue sd * |ev (qF sd) (L *ᵥ simple a)|) * |ev (pF sd) (L *ᵥ v)| := by
    rw [show p.a = _ from h1,abs_mul,abs_mul,abs_neg,abs_of_pos c];ring
  have ef : |p.f| = (residue sd * |ev (qF sd) (L *ᵥ simple a)|) * (u * |ev (qF sd) (L *ᵥ v)|) := by
    rw [show p.f = _ from h2];split <;>
      simp only [abs_mul,abs_neg,abs_one,one_mul,abs_of_pos c,←hu] <;> ring
  rw [Point.central,Period,mass_eq hq sd ht tr a v,massK,←mul_zero (LP.eval sd.ρ (actual U a).q),
    mul_lt_mul_iff_right₀ anc,neg_mul,neg_mul,neg_lt_zero,mul_assoc,mul_pos_iff_of_pos_left c]
  rw [ea,ef,mul_left_comm sd.ρ (residue sd * _),mul_left_comm sd.ρ (residue sd * _),
    mul_le_mul_iff_right₀ scale,mul_lt_mul_iff_right₀ scale,mul_zero]

variable {m : Meter}

lemma geom_to_tests (hq : Base Q) (sd : SpectralData Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (bd : Bounds sd) (pr : Periods sd) (z : Start U a m) :
    Admissible U z.device (heightRow U a sd.ρ) := by
  have hr := transported_root hq.sk hq.up sd tr.1 ht
  have chk (v : Vec n) : Correct (z.device.verdict v) n sd.ρ (LP.eval sd.ρ z.d.q) (z.d.pt sd.ρ v) := by
    exact z.d.correct (s:=plain z.s) (by rw [z.eq];exact hr.exact) hr.one_lt (z.nz hr) _
  have qpos := z.nz hr
  rw [z.frm] at qpos
  have mu2 : mu n sd.ρ (LP.eval sd.ρ (actual U a).q) ^ 2 =
      LP.eval sd.ρ (actual U a).q * tau n sd.ρ ^ 2 := by
    rw [mu,mul_pow,Real.sq_sqrt qpos.le,mul_comm]
  obtain ⟨u,hpos,per⟩ := period_eq hq sd ht tr a
  have central (v : Vec n) : (z.device.verdict v).central ↔ Period sd u (L *ᵥ v) := by
    rw [(chk v).central,z.frm,per]
  constructor
  · intro b r i
    obtain ⟨low,hi⟩ := bd.root _ (hidden_root hq tr r i)
    rw [(chk _).column,z.frm,Point.checked,mu2,mass_eq hq sd ht tr a,abs_mul,abs_of_pos qpos]
    exact ⟨mul_le_mul_of_nonneg_left low qpos.le,by
      rw [←mul_add];exact mul_nonneg qpos.le (neg_le_iff_add_nonneg.mp hi)⟩
  · intro b r x y ne hxy
    have diff : L *ᵥ b.X x ≠ L *ᵥ b.X y := by
      intro hz
      have h := hidden_indep hq ht tr (r.inv ht) ne (-1) 1 (by rw [hz,neg_one_smul,one_smul,neg_add_cancel])
      exact one_ne_zero h
    have pair := (pair_hidden hq tr.1 (b.X x) (b.X y)).trans hxy
    have low := bd.diff _ _ (hidden_root hq tr r x) (hidden_root hq tr r y) diff pair
    rw [(chk _).gap,z.frm,mu2,mass_eq hq sd ht tr a,mulVec_sub]
    exact mul_le_mul_of_nonneg_left low qpos.le
  · intro b r x y ne X Y b' r' j k l kn ln eq Z
    have root := hidden_root hq tr r' j
    have hz := (central _).mp Z
    rw [eq,mulVec_add,mulVec_smul,mulVec_smul] at root hz
    exact pr u hpos _ _ (hidden_root hq tr r x) (hidden_root hq tr r y)
      (hidden_indep hq ht tr (r.inv ht) ne) ((central _).mp X) ((central _).mp Y) k l kn ln root hz

end QuiverMutation.Plane.Free
