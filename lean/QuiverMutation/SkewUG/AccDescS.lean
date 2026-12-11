import QuiverMutation.SkewP.SeedOrderS
import QuiverMutation.SkewSel.ChamberS
import QuiverMutation.Descent

/-!
# Descent states for skew-symmetrizable `B` (SKEWAFF3, the symmetrizable ACCEL-R)

Symmetrizable version of `Descent.lean` (writeup Algorithm 2). For `IsSymz d B` the invariant form is
`(u, v) = bil (symz d B) u v`, the coroot pairing of a real root `u` is `⟨u^∨, x⟩ = cpS d B u x = (u, x)/ℓ(u)`
(`ℓ = rootLen`), and the reflection in `u` is `reflMatS d B u` (`x ↦ x - ⟨u^∨, x⟩ u`).

* `DStepS`: replace `γ_i` by `±s_{γ_j}(γ_i) = ±(γ_i - ⟨γ_j^∨, γ_i⟩ γ_j)` when `(γ_i, γ_j) > 0` and this lowers the
  height; `DInvS`: roots of `P_φ`, a basis of `ℤⁿ`, reflections generating `W`; `DStepS.inv` keeps it.
* Weyl group facts for the (non-symmetric) `cartan B`: `IsW.exists_invS`, `IsW.symz`, and the finiteness of
  inversion sets `invW_finiteS`, `posSys_inv_finiteS`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The coroot pairing `⟨u^∨, x⟩ = (u, x)/ℓ(u)`. -/
def cpS (d : Fin n → ℤ) (B : Mat n) (u x : Vec n) : ℤ := bil (symz d B) u x / rootLen d B u

lemma refl_eq (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) (x : Vec n) :
    reflMatS d B u *ᵥ x = x - cpS d B u x • u := reflMatS_mulVec h hu x

lemma cpS_mul (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) (x : Vec n) :
    rootLen d B u * cpS d B u x = bil (symz d B) u x :=
  Int.mul_ediv_cancel' (realRoot_rootLen_dvd h hu x)

lemma cpS_pos_iff (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) (x : Vec n) :
    0 < cpS d B u x ↔ 0 < bil (symz d B) u x := by
  have h1 := cpS_mul h hu x
  have h2 := realRoot_rootLen_pos h hu
  rw [← h1]
  constructor
  · intro hc; exact mul_pos h2 hc
  · intro hc; exact pos_of_mul_pos_right hc h2.le

lemma cpS_nonpos_iff (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) (x : Vec n) :
    cpS d B u x ≤ 0 ↔ bil (symz d B) u x ≤ 0 := by
  rw [← not_lt, ← not_lt, cpS_pos_iff h hu]

lemma cpS_self (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) : cpS d B u u = 2 := by
  unfold cpS
  rw [realRoot_bil_self h hu, Int.mul_ediv_cancel _ (realRoot_rootLen_pos h hu).ne']

lemma ev_sub_smul' (φ : Fin n → ℝ) (x y : Vec n) (c : ℤ) : ev φ (x - c • y) = ev φ x - c * ev φ y := by
  simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]

lemma bil_symz_sub_smul_left (x y z : Vec n) (c : ℤ) :
    bil (symz d B) (x - c • y) z = bil (symz d B) x z - c * bil (symz d B) y z := bil_sub_smul_left _ _ _ _ _

lemma bil_symz_sub_smul_right (x y z : Vec n) (c : ℤ) :
    bil (symz d B) z (x - c • y) = bil (symz d B) z x - c * bil (symz d B) z y := bil_sub_smul_right _ _ _ _ _

/-- One step of the symmetrizable descent. -/
inductive DStepS (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | step (Γ : Fin n → Vec n) (i j : Fin n) (hij : i ≠ j) (hα : 0 < bil (symz d B) (Γ i) (Γ j))
      (hdec : |ev φ (Γ i) - cpS d B (Γ j) (Γ i) * ev φ (Γ j)| < ev φ (Γ i)) :
      DStepS d B φ Γ (Function.update Γ i (normPos φ (Γ i - cpS d B (Γ j) (Γ i) • Γ j)))

/-- The invariant of the descent: roots of `P_φ`, a basis, reflections generating `W`. -/
structure DInvS (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (Γ : Fin n → Vec n) : Prop where
  pos : ∀ i, Γ i ∈ PosSys B φ
  unimod : IsUnit (colMat Γ).det
  gen : ∀ k, IsWgenS d B Γ (rS B k)

lemma smul_pm_realRoot (h : IsSymz d B) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x : Vec n}
    (hx : IsRealRoot (cartan B) x) : IsRealRoot (cartan B) (ε • x) := by
  rcases hε with rfl | rfl
  · simpa using hx
  · simpa using Skew.realRoot_neg h hx

lemma reflMatS_smul_pm (h : IsSymz d B) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x : Vec n}
    (hx : IsRealRoot (cartan B) x) : reflMatS d B (ε • x) = reflMatS d B x := by
  rcases hε with rfl | rfl
  · simp
  · simpa using Skew.reflMatS_neg h hx

/-- Replacing `γ_i` by `±s_{γ_j}(γ_i)` (`i ≠ j`) keeps the basis and the generation property. -/
lemma inv_update_refl (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {Γ : Fin n → Vec n}
    (hinv : DInvS d B φ Γ) {i j : Fin n} (hij : i ≠ j) :
    DInvS d B φ (Function.update Γ i (normPos φ (reflMatS d B (Γ j) *ᵥ Γ i))) := by
  have hj := (hinv.pos j).1
  set x := reflMatS d B (Γ j) *ᵥ Γ i with hx
  have hrefl : x = Γ i - cpS d B (Γ j) (Γ i) • Γ j := refl_eq h hj _
  obtain ⟨ε, hε, hnx⟩ := normPos_eq φ x
  have hxroot : IsRealRoot (cartan B) x := realRoot_reflMatS h hj (hinv.pos i).1
  refine ⟨fun l => ?_, ?_, fun k => ?_⟩
  · by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      refine ⟨?_, ?_⟩
      · rw [hnx]; exact smul_pm_realRoot h hε hxroot
      · rw [ev_normPos]; exact abs_pos.2 (hgen x hxroot)
    · rw [Function.update_of_ne hl]; exact hinv.pos l
  · rw [colMat_update, hnx, det_updateCol_smul]
    have : (colMat Γ).updateCol i x =
        (colMat Γ).updateCol i (fun k => colMat Γ k i + (-cpS d B (Γ j) (Γ i)) • colMat Γ k j) := by
      congr 1; ext k; simp [hrefl, colMat, sub_eq_add_neg]
    rw [this, det_updateCol_add_smul_self _ hij]
    rcases hε with rfl | rfl
    · simpa using hinv.unimod
    · simpa using hinv.unimod
  · set Γ' := Function.update Γ i (normPos φ x)
    have hj' : Γ' j = Γ j := by simp [Γ', Function.update_of_ne (Ne.symm hij)]
    have hi' : Γ' i = ε • x := by simp [Γ', hnx]
    have hsi : IsWgenS d B Γ' (reflMatS d B (Γ i)) := by
      have e1 : Γ i = reflMatS d B (Γ j) *ᵥ x := by rw [hx, reflMatS_invol h hj]
      have e2 : reflMatS d B (Γ i) = reflMatS d B (Γ' j) * reflMatS d B (Γ' i) * reflMatS d B (Γ' j) := by
        rw [hj', hi', reflMatS_smul_pm h hε hxroot]
        conv_lhs => rw [e1]
        exact SkewP.reflMatS_conj h hj hxroot
      rw [e2]
      exact ((IsWgenS.gen j).comp (IsWgenS.gen i)).comp (IsWgenS.gen j)
    refine (hinv.gen k).mono fun l => ?_
    by_cases hl : l = i
    · subst hl; exact hsi
    · have : Γ' l = Γ l := by simp [Γ', Function.update_of_ne hl]
      rw [← this]; exact IsWgenS.gen l

/-- The descent step preserves the invariant. -/
lemma DStepS.inv (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {Γ Γ' : Fin n → Vec n}
    (hs : DStepS d B φ Γ Γ') (hinv : DInvS d B φ Γ) : DInvS d B φ Γ' := by
  cases hs with
  | step i j hij hα hdec =>
    have := inv_update_refl h hgen hinv hij
    rwa [refl_eq h (hinv.pos j).1] at this

lemma DStepS.ev_le {φ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (hs : DStepS d B φ Γ Γ') (l : Fin n) :
    ev φ (Γ' l) ≤ ev φ (Γ l) := by
  cases hs with
  | step i j hij hα hdec =>
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, ev_normPos, ev_sub_smul']; exact hdec.le
    · rw [Function.update_of_ne hl]

/-- The changed vector of a descent step. -/
lemma DStepS.frame {φ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (hs : DStepS d B φ Γ Γ') :
    ∃ i j, i ≠ j ∧ (∀ k, k ≠ i → Γ' k = Γ k) ∧ ev φ (Γ' i) < ev φ (Γ i) := by
  cases hs with
  | step i j hij hα hdec =>
    refine ⟨i, j, hij, fun k hk => Function.update_of_ne hk _ _, ?_⟩
    rw [Function.update_self, ev_normPos, ev_sub_smul']; exact hdec

/-! ### The Weyl group of a symmetrizable `cartan B` -/

lemma isW_inv {M : Mat n} (hM : IsW (cartan B) M) :
    ∃ N, IsW (cartan B) N ∧ N * M = 1 ∧ M * N = 1 := by
  induction hM with
  | one => exact ⟨1, .one, by simp, by simp⟩
  | @mul i M _ ih =>
    obtain ⟨N, hN, h1, h2⟩ := ih
    have hrr : reflMat (cartan B) (simple i) * reflMat (cartan B) (simple i) = 1 := r_mul_r_S B i
    refine ⟨N * reflMat (cartan B) (simple i), hN.comp (isW_simple i), ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat (cartan B) (simple i)), hrr, Matrix.one_mul, h1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.one_mul, hrr]

lemma isW_symz (h : IsSymz d B) {M : Mat n} (hM : IsW (cartan B) M) (x y : Vec n) :
    bil (symz d B) (M *ᵥ x) (M *ᵥ y) = bil (symz d B) x y := by
  induction hM with
  | one => simp
  | mul i _ ih =>
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (bil_symz_r h i _ _).trans ih

/-- An element of `W` makes only finitely many positive roots negative. -/
lemma invW_finiteS (h : IsSymz d B) {M : Mat n} (hM : IsW (cartan B) M) :
    {u : Vec n | PosRoot B u ∧ ¬ Nonneg (M *ᵥ u)}.Finite := by
  induction hM with
  | one =>
    convert Set.finite_empty
    ext u; simp only [Set.mem_setOf_eq, one_mulVec, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun h => h.2
  | @mul i M hM ih =>
    obtain ⟨N, -, hNM, -⟩ := isW_inv hM
    refine (ih.union (Set.finite_singleton (N *ᵥ simple i))).subset ?_
    rintro u ⟨hu, hneg⟩
    rw [← mulVec_mulVec] at hneg
    by_cases hMu : Nonneg (M *ᵥ u)
    · right
      have hroot : IsRealRoot (cartan B) (M *ᵥ u) := hM.isRealRoot hu.1
      have : M *ᵥ u = simple i := by
        by_contra hne
        exact hneg (reflSimple_nonneg_of_neS h hroot hMu hne)
      show u = N *ᵥ simple i
      rw [← this, mulVec_mulVec, hNM, one_mulVec]
    · left; exact ⟨hu, hMu⟩

/-- For `P_φ = w₀Δ⁺` and `g ∈ W`, only finitely many `β ∈ P_φ` have `g β ∉ P_φ`. -/
lemma posSys_inv_finiteS (h : IsSymz d B) {φ : Fin n → ℝ} {w0 : Mat n}
    (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {g : Mat n} (hg : IsW (cartan B) g) :
    {β : Vec n | β ∈ PosSys B φ ∧ g *ᵥ β ∉ PosSys B φ}.Finite := by
  obtain ⟨N0, hN0, hN0w, hwN0⟩ := isW_inv hw0
  have hh : IsW (cartan B) (N0 * g * w0) := (hN0.comp hg).comp hw0
  refine ((invW_finiteS h hh).image (w0 *ᵥ ·)).subset ?_
  rintro β ⟨hβ, hgβ⟩
  rw [hP] at hβ hgβ
  obtain ⟨u, hu, rfl⟩ := hβ
  refine ⟨u, ⟨hu, fun hnn => hgβ ?_⟩, rfl⟩
  refine ⟨(N0 * g * w0) *ᵥ u, ⟨hh.isRealRoot hu.1, hnn⟩, ?_⟩
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hwN0, Matrix.one_mul]

lemma isW_kprod (l : List (Fin n)) : IsW (cartan B) (Kac.prod (cartan B) l) := by
  induction l with
  | nil => exact .one
  | cons a l ih => rw [Kac.prod_cons]; exact IsW.mul a ih


/-- Reflections in real roots are in `W`. -/
lemma isW_reflMatS (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    IsW (cartan B) (reflMatS d B v) := by
  obtain ⟨l, hl⟩ := reflMatS_eq_prod h hv
  rw [hl]
  exact isW_kprod l

end QuiverMutation.SkewUG.AccS
