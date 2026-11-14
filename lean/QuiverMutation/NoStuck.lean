import QuiverMutation.Axioms.Dyer

/-!
# Lemma `nostuck` (writeup §5.5)

Let `φ` be generic with finite inversion set, and `γ ≠ γ'` in `P_φ` with `α = (γ, γ') > 0`. Then
`|φ(γ) - α φ(γ')| < φ(γ)` or `|φ(γ') - α φ(γ)| < φ(γ')`: the descent cannot get stuck.

The dihedral group `W' = ⟨s_γ, s_{γ'}⟩` has normal form `ω^k` or `ω^k s_γ` (`ω = s_γ s_{γ'}`). Since
reflections have determinant `-1`, a reflection in `W'` is `s_δ` with `δ = ω^m γ` or `ω^m s_γ γ'`.
So its root is `±δ = aγ + bγ'` with integers `a² + αab + b² = 1`. For `α ≥ 3` such roots that are
positive for `φ` pair positively with each other, contradicting the obtuse canonical simple system
of Deodhar–Dyer; for `α = 2` the roots `ω^k γ = γ + 2k(γ - γ')` all have height `φ(γ)`,
contradicting Lemma `tits`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Reflections have determinant `-1` -/

lemma det_reflMat {S : Mat n} {v : Vec n} (hv : bil S v v = 2) : (reflMat S v).det = -1 := by
  have h : reflMat S v = 1 + replicateCol Unit (-v) * replicateRow Unit (v ᵥ* S) := by
    rw [reflMat, ← vecMulVec_eq Unit, neg_vecMulVec, sub_eq_add_neg]
  rw [h, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, ← dotProduct_mulVec]
  change 1 + -bil S v v = -1
  rw [hv]; norm_num

/-- A reflection determines its root up to sign. -/
lemma eq_or_eq_neg_of_reflMat_eq {S : Mat n} (hS : IsCartanLike S) {v w : Vec n}
    (hv : bil S v v = 2) (hw : bil S w w = 2) (h : reflMat S v = reflMat S w) : v = w ∨ v = -w := by
  have h1 : reflMat S w *ᵥ v = -v := by rw [← h, reflMat_mulVec_self hv]
  rw [reflMat_mulVec] at h1
  -- `2v = (w, v) w`
  have h2 : (2 : ℤ) • v = bil S w v • w := by
    have := congrArg (fun x => x + bil S w v • w + v) h1; simp at this
    rw [two_smul]; linear_combination (exp := 1) this
  have h3 : bil S w v * bil S w v = 4 := by
    have := congrArg (fun x => bil S x v) h2
    simp only [bil, smul_dotProduct, smul_eq_mul] at this
    have hv' : v ⬝ᵥ (S *ᵥ v) = 2 := hv
    rw [hv'] at this
    simp only [bil]; linarith
  have hc : bil S w v = 2 ∨ bil S w v = -2 := by
    have : (bil S w v - 2) * (bil S w v + 2) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hc with hc | hc
  · left; ext i; have := congrFun h2 i; simp [hc] at this; omega
  · right; ext i; have := congrFun h2 i; simp [hc] at this; simp; omega

/-! ### The dihedral group `⟨s_γ, s_{γ'}⟩` -/

section Dihedral

variable {S : Mat n} (hS : IsCartanLike S) {γ γ' : Vec n} (hγ : bil S γ γ = 2)
  (hγ' : bil S γ' γ' = 2)

/-- A reflection as a unit. -/
def reflUnit {v : Vec n} (hv : bil S v v = 2) : (Mat n)ˣ :=
  ⟨reflMat S v, reflMat S v, reflMat_mul_self hv, reflMat_mul_self hv⟩

omit hS in
include hγ hγ' in
/-- `s_γ ω^k s_γ = ω^{-k}`. -/
lemma refl_conj_zpow (k : ℤ) :
    reflUnit hγ * (reflUnit hγ * reflUnit hγ') ^ k * reflUnit hγ =
      (reflUnit hγ * reflUnit hγ') ^ (-k) := by
  set s := reflUnit hγ
  set s' := reflUnit hγ'
  have hs : s * s = 1 := Units.ext (reflMat_mul_self hγ)
  have hs' : s' * s' = 1 := Units.ext (reflMat_mul_self hγ')
  have hsinv : s⁻¹ = s := by rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right hs]
  have h1 : s * (s * s') * s = (s * s')⁻¹ := by
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hs', hsinv, ← mul_assoc, hs, one_mul]
  have hconj : s * (s * s') ^ k * s = (s * (s * s') * s) ^ k := by
    have := map_zpow (MulAut.conj s) (s * s') k
    simp only [MulAut.conj_apply, hsinv] at this
    exact this
  rw [hconj, h1, _root_.inv_zpow']

omit hS in
include hγ hγ' in
/-- **Dihedral normal form**: every element of `⟨s_γ, s_{γ'}⟩` is `ω^k` or `ω^k s_γ`. -/
lemma dihedral_normal_form {M : Mat n} (hM : IsWgenI S ![γ, γ'] M) :
    ∃ k : ℤ, M = ((reflUnit hγ * reflUnit hγ') ^ k : (Mat n)ˣ).val ∨
      M = ((reflUnit hγ * reflUnit hγ') ^ k * reflUnit hγ : (Mat n)ˣ).val := by
  set s := reflUnit hγ
  set s' := reflUnit hγ'
  set ω := s * s'
  have hs : s * s = 1 := Units.ext (reflMat_mul_self hγ)
  have hs' : s' = s * ω := by rw [← mul_assoc, hs, one_mul]
  have hconj := refl_conj_zpow hγ hγ'
  -- `s ω^k = ω^{-k} s`
  have hcomm : ∀ k : ℤ, s * ω ^ k = ω ^ (-k) * s := by
    intro k
    calc s * ω ^ k = s * ω ^ k * s * s := by rw [mul_assoc _ s s, hs, mul_one]
      _ = ω ^ (-k) * s := by rw [hconj k]
  induction hM with
  | one => exact ⟨0, Or.inl (by simp)⟩
  | @mul i M _ ih =>
    obtain ⟨k, hk | hk⟩ := ih
    · fin_cases i
      · refine ⟨-k, Or.inr ?_⟩
        rw [hk]; change (s * ω ^ k).val = _; rw [hcomm]
      · refine ⟨-(k + 1), Or.inr ?_⟩
        rw [hk]; change (s' * ω ^ k).val = _
        rw [hs', mul_assoc, ← _root_.zpow_one_add, hcomm, add_comm]
    · fin_cases i
      · refine ⟨-k, Or.inl ?_⟩
        rw [hk]; change (s * (ω ^ k * s)).val = _
        rw [← mul_assoc, hcomm, mul_assoc, hs, mul_one]
      · refine ⟨-(k + 1), Or.inl ?_⟩
        rw [hk]; change (s' * (ω ^ k * s)).val = _
        rw [hs', mul_assoc, ← mul_assoc ω, ← _root_.zpow_one_add, ← mul_assoc, hcomm, mul_assoc, hs,
          mul_one, add_comm]

end Dihedral


/-! ### Reflections in `⟨s_γ, s_{γ'}⟩` -/

lemma isW_zpow_of {S : Mat n} {u : (Mat n)ˣ} (h1 : IsW S u.val) (h2 : IsW S (u⁻¹).val) (m : ℤ) :
    IsW S (u ^ m).val ∧ IsW S ((u ^ m)⁻¹).val := by
  have hnat : ∀ k : ℕ, IsW S (u ^ k).val ∧ IsW S ((u⁻¹) ^ k).val := by
    intro k; induction k with
    | zero => simp; exact IsW.one
    | succ k ih =>
      rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul]
      exact ⟨ih.1.comp h1, ih.2.comp h2⟩
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simp only [zpow_natCast, ← inv_pow]; exact hnat k
  · simp only [_root_.zpow_neg, zpow_natCast, inv_inv, ← inv_pow]; exact ⟨(hnat k).2, (hnat k).1⟩

lemma det_units_zpow_eq_one {u : (Mat n)ˣ} (h : u.val.det = 1) (m : ℤ) : ((u ^ m).val).det = 1 := by
  have hu : Units.map (Matrix.detMonoidHom : Mat n →* ℤ) u = 1 := by
    ext; simpa using h
  have h2 : Units.map (Matrix.detMonoidHom : Mat n →* ℤ) (u ^ m) = 1 := by
    rw [map_zpow, hu, _root_.one_zpow]
  have h3 : (Units.map (Matrix.detMonoidHom : Mat n →* ℤ) (u ^ m)).val = 1 := by rw [h2]; rfl
  rw [Units.coe_map] at h3
  exact h3

section Dihedral2

variable {S : Mat n} (hS : IsCartanLike S) {γ γ' : Vec n} (hγ : bil S γ γ = 2)
  (hγ' : bil S γ' γ' = 2) (hγW : IsW S (reflMat S γ)) (hγ'W : IsW S (reflMat S γ'))

/-- `x` lies in the `ℤ`-span of `γ, γ'`. -/
def InSpan2 (γ γ' x : Vec n) : Prop := ∃ a b : ℤ, x = a • γ + b • γ'

omit hS hγ hγ' in
lemma inSpan2_refl {v : Vec n} (hv : v = γ ∨ v = γ') {x : Vec n} (hx : InSpan2 γ γ' x) :
    InSpan2 γ γ' (reflMat S v *ᵥ x) := by
  obtain ⟨a, b, rfl⟩ := hx
  rw [reflMat_mulVec]
  rcases hv with rfl | rfl
  · exact ⟨a - bil S v (a • v + b • γ'), b, by
      ext i; simp [sub_smul]; ring⟩
  · exact ⟨a, b - bil S v (a • γ + b • v), by
      ext i; simp [sub_smul]; ring⟩

omit hγ hγ' in
include hS in
lemma bil_comb (a b : ℤ) : bil S (a • γ + b • γ') (a • γ + b • γ') =
    a ^ 2 * bil S γ γ + 2 * a * b * bil S γ γ' + b ^ 2 * bil S γ' γ' := by
  have hc : bil S γ' γ = bil S γ γ' := bil_comm hS γ' γ
  have e : bil S (a • γ + b • γ') (a • γ + b • γ') =
      a * a * bil S γ γ + a * b * bil S γ γ' + b * a * bil S γ' γ + b * b * bil S γ' γ' := by
    simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]; ring
  rw [e, hc]; ring

include hS hγ hγ' hγW hγ'W in
/-- **Reflections in the dihedral group** have roots `aγ + bγ'` with `a² + αab + b² = 1`. -/
lemma refl_mem_dihedral {χ : Vec n} (hχ : bil S χ χ = 2)
    (hM : IsWgenI S ![γ, γ'] (reflMat S χ)) :
    ∃ a b : ℤ, χ = a • γ + b • γ' ∧ a ^ 2 + bil S γ γ' * a * b + b ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := dihedral_normal_form hγ hγ' hM
  obtain ⟨s, hsdef⟩ : ∃ s, s = reflUnit hγ := ⟨_, rfl⟩
  obtain ⟨s', hs'def⟩ : ∃ s', s' = reflUnit hγ' := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = s * s' := ⟨_, rfl⟩
  rw [← hsdef, ← hs'def, ← hω] at hk
  have hsv : s.val = reflMat S γ := by rw [hsdef]; rfl
  have hs'v : s'.val = reflMat S γ' := by rw [hs'def]; rfl
  have hs : s * s = 1 := Units.ext (by rw [Units.val_mul, hsv, reflMat_mul_self hγ]; rfl)
  have hconj := refl_conj_zpow hγ hγ'
  rw [← hsdef, ← hs'def, ← hω] at hconj
  have hcomm : ∀ k : ℤ, s * ω ^ k = ω ^ (-k) * s := by
    intro k
    calc s * ω ^ k = s * ω ^ k * s * s := by rw [mul_assoc _ s s, hs, mul_one]
      _ = ω ^ (-k) * s := by rw [hconj k]
  have hωW : IsW S ω.val := by rw [hω, Units.val_mul, hsv, hs'v]; exact hγW.comp hγ'W
  have hωiW : IsW S (ω⁻¹).val := by
    rw [hω, _root_.mul_inv_rev, Units.val_mul]
    have h1 : (s'⁻¹).val = reflMat S γ' := by rw [hs'def]; rfl
    have h2 : (s⁻¹).val = reflMat S γ := by rw [hsdef]; rfl
    rw [h1, h2]; exact hγ'W.comp hγW
  have hdetω : (ω.val).det = 1 := by
    rw [hω, Units.val_mul, hsv, hs'v, det_mul, det_reflMat hγ, det_reflMat hγ']; norm_num
  -- the span is preserved by `ω^m`
  have hstep : ∀ (M : Mat n) (L : List (Vec n)), (∀ v ∈ L, v = γ ∨ v = γ') →
      M = (L.map fun v => reflMat S v).prod →
      ∀ x, InSpan2 γ γ' x → InSpan2 γ γ' (M *ᵥ x) := by
    intro M L hL hM x hx
    subst hM
    induction L with
    | nil => simpa using hx
    | cons v L ih =>
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
      exact inSpan2_refl (hL v (by simp)) (ih (fun w hw => hL w (by simp [hw])))
  have h1 : ∀ x, InSpan2 γ γ' x → InSpan2 γ γ' (ω.val *ᵥ x) :=
    hstep _ [γ, γ'] (by simp) (by rw [hω, Units.val_mul, hsv, hs'v]; simp)
  have h2 : ∀ x, InSpan2 γ γ' x → InSpan2 γ γ' ((ω⁻¹).val *ᵥ x) := by
    refine hstep _ [γ', γ] (by simp) ?_
    rw [hω, _root_.mul_inv_rev, Units.val_mul]
    have e1 : (s'⁻¹).val = reflMat S γ' := by rw [hs'def]; rfl
    have e2 : (s⁻¹).val = reflMat S γ := by rw [hsdef]; rfl
    rw [e1, e2]; simp
  have hspan : ∀ (m : ℤ) (x : Vec n), InSpan2 γ γ' x → InSpan2 γ γ' ((ω ^ m).val *ᵥ x) := by
    have hnat : ∀ k : ℕ, ∀ x, InSpan2 γ γ' x → InSpan2 γ γ' ((ω ^ k).val *ᵥ x) ∧
        InSpan2 γ γ' (((ω⁻¹) ^ k).val *ᵥ x) := by
      intro k; induction k with
      | zero => intro x hx; refine ⟨?_, ?_⟩ <;> simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ, pow_succ, Units.val_mul (ω ^ k) ω, Units.val_mul (ω⁻¹ ^ k) ω⁻¹,
          ← mulVec_mulVec, ← mulVec_mulVec]
        exact ⟨(ih _ (h1 x hx)).1, (ih _ (h2 x hx)).2⟩
    intro m x hx
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast]; exact (hnat k x hx).1
    · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; exact (hnat k x hx).2
  -- conjugation by `ω^m`
  have hconjm : ∀ (m : ℤ) (v : Vec n), (ω ^ m).val * reflMat S v * ((ω ^ m)⁻¹).val =
      reflMat S ((ω ^ m).val *ᵥ v) := by
    intro m v
    obtain ⟨hW1, -⟩ := isW_zpow_of hωW hωiW m
    exact (reflMat_mulVec_conj hS hW1 (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) v).symm
  -- from a root `δ` of the span with `s_χ = s_δ` to the conclusion
  have hfinish : ∀ δ : Vec n, bil S δ δ = 2 → InSpan2 γ γ' δ → reflMat S χ = reflMat S δ →
      ∃ a b : ℤ, χ = a • γ + b • γ' ∧ a ^ 2 + bil S γ γ' * a * b + b ^ 2 = 1 := by
    intro δ hδ hspanδ h
    obtain ⟨a, b, hab⟩ := hspanδ
    have hQ : a ^ 2 + bil S γ γ' * a * b + b ^ 2 = 1 := by
      have := hδ; rw [hab, bil_comb hS, hγ, hγ'] at this; nlinarith
    rcases eq_or_eq_neg_of_reflMat_eq hS hχ hδ h with h1 | h1
    · exact ⟨a, b, h1.trans hab, hQ⟩
    · exact ⟨-a, -b, by rw [h1, hab]; ext i; simp; ring, by nlinarith⟩
  rcases hk with hk | hk
  · exfalso
    have := det_units_zpow_eq_one hdetω k
    rw [← hk, det_reflMat hχ] at this; norm_num at this
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · -- `ω^{2m} s = ω^m s ω^{-m}`
    have hU : ω ^ k * s = ω ^ m * s * (ω ^ m)⁻¹ := by
      rw [hm, mul_assoc, ← _root_.zpow_neg, hcomm (-m), neg_neg, ← mul_assoc, ← _root_.zpow_add, two_mul]
    refine hfinish ((ω ^ m).val *ᵥ γ) ?_ (hspan m γ ⟨1, 0, by simp⟩) ?_
    · rw [(isW_zpow_of hωW hωiW m).1.bil_mulVec hS]; exact hγ
    · rw [hk, hU, Units.val_mul, Units.val_mul, hsv, hconjm]
  · -- `ω^{2m+1} s = ω^m (ω s) ω^{-m}`, and `ω s = s_γ s_{γ'} s_γ = s_{s_γ γ'}`
    have hU : ω ^ k * s = ω ^ m * (ω * s) * (ω ^ m)⁻¹ := by
      rw [hm, mul_assoc, mul_assoc, ← _root_.zpow_neg, hcomm (-m), neg_neg, ← mul_assoc ω,
        ← _root_.zpow_one_add, ← mul_assoc, ← _root_.zpow_add]
      congr 2; ring
    have hωs : (ω * s).val = reflMat S (reflMat S γ *ᵥ γ') := by
      have := reflMat_mulVec_conj hS hγW (reflMat_mul_self hγ) (reflMat_mul_self hγ) γ'
      rw [this, hω, Units.val_mul, Units.val_mul, hsv, hs'v]
    refine hfinish ((ω ^ m).val *ᵥ (reflMat S γ *ᵥ γ')) ?_
      (hspan m _ (inSpan2_refl (Or.inl rfl) ⟨0, 1, by simp⟩)) ?_
    · rw [(isW_zpow_of hωW hωiW m).1.bil_mulVec hS, hγW.bil_mulVec hS]; exact hγ'
    · rw [hk, hU, Units.val_mul, Units.val_mul, hωs, hconjm]

end Dihedral2


/-! ### The two branches of `a² + αab + b² = 1` -/

/-- For `α ≥ 3` and `r = h'/h ∈ [2/α, α/2]`: if `a + rb > 0` and `a² + αab + b² = 1` then both
factors `a + μ₊b`, `a + μ₋b` are positive. -/
lemma branch_pos {α : ℤ} (hα : 3 ≤ α) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h')
    (h1 : 2 * h ≤ α * h') (h2 : 2 * h' ≤ α * h) {a b : ℤ} (hQ : a ^ 2 + α * a * b + b ^ 2 = 1)
    (hp : 0 < a * h + b * h') :
    0 < (a : ℝ) + (α + Real.sqrt ((α : ℝ) ^ 2 - 4)) / 2 * b ∧
      0 < (a : ℝ) + (α - Real.sqrt ((α : ℝ) ^ 2 - 4)) / 2 * b := by
  have hA : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  set D := Real.sqrt ((α : ℝ) ^ 2 - 4)
  have hD2 : D ^ 2 = (α : ℝ) ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hD0 : 0 < D := Real.sqrt_pos.2 (by nlinarith)
  have hDA : D < (α : ℝ) := by nlinarith
  set L1 := (a : ℝ) + ((α : ℝ) + D) / 2 * b
  set L2 := (a : ℝ) + ((α : ℝ) - D) / 2 * b
  have hQ' : L1 * L2 = 1 := by
    have : ((a : ℝ)) ^ 2 + (α : ℝ) * a * b + (b : ℝ) ^ 2 = 1 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hQ; push_cast at this; linarith
    simp only [L1, L2]; nlinarith
  -- `a + r b` is a convex combination of `L1` and `L2`
  set r := h' / h
  have hr1 : 2 / (α : ℝ) ≤ r := by
    rw [div_le_div_iff₀ (by linarith) hh]; linarith
  have hr2 : r ≤ (α : ℝ) / 2 := by
    rw [div_le_div_iff₀ hh (by norm_num)]; linarith
  have hμm : ((α : ℝ) - D) / 2 ≤ 2 / (α : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hμp : (α : ℝ) / 2 ≤ ((α : ℝ) + D) / 2 := by linarith
  set t := (r - ((α : ℝ) - D) / 2) / D
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hD0.le
  have ht1 : t ≤ 1 := by rw [div_le_one hD0]; linarith
  have hcomb : (a : ℝ) + r * b = (1 - t) * L2 + t * L1 := by
    simp only [L1, L2, t]; field_simp; ring
  have hpos : 0 < (a : ℝ) + r * b := by
    have : (a : ℝ) + r * b = (a * h + b * h') / h := by simp only [r]; field_simp
    rw [this]; exact div_pos (by exact_mod_cast hp) hh
  by_contra hcon
  rw [not_and_or, not_lt, not_lt] at hcon
  rcases hcon with h3 | h3
  · have h4 : L1 < 0 := lt_of_le_of_ne h3 (fun e => by rw [e, zero_mul] at hQ'; norm_num at hQ')
    have h5 : L2 < 0 := by
      by_contra h6; push Not at h6; nlinarith
    nlinarith
  · have h4 : L2 < 0 := lt_of_le_of_ne h3 (fun e => by rw [e, mul_zero] at hQ'; norm_num at hQ')
    have h5 : L1 < 0 := by
      by_contra h6; push Not at h6; nlinarith
    nlinarith

/-- Two roots on the positive branch pair positively. -/
lemma branch_pairing_pos {α : ℤ} (hα : 3 ≤ α) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h')
    (h1 : 2 * h ≤ α * h') (h2 : 2 * h' ≤ α * h) {a b a' b' : ℤ}
    (hQ : a ^ 2 + α * a * b + b ^ 2 = 1) (hQ' : a' ^ 2 + α * a' * b' + b' ^ 2 = 1)
    (hp : 0 < a * h + b * h') (hp' : 0 < a' * h + b' * h') :
    0 < 2 * a * a' + α * (a * b' + a' * b) + 2 * b * b' := by
  obtain ⟨p1, p2⟩ := branch_pos hα hh hh' h1 h2 hQ hp
  obtain ⟨q1, q2⟩ := branch_pos hα hh hh' h1 h2 hQ' hp'
  have hA : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  set D := Real.sqrt ((α : ℝ) ^ 2 - 4)
  have hD2 : D ^ 2 = (α : ℝ) ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have key : (2 * a * a' + α * (a * b' + a' * b) + 2 * b * b' : ℝ) =
      ((a : ℝ) + ((α : ℝ) + D) / 2 * b) * ((a' : ℝ) + ((α : ℝ) - D) / 2 * b') +
      ((a : ℝ) + ((α : ℝ) - D) / 2 * b) * ((a' : ℝ) + ((α : ℝ) + D) / 2 * b') := by
    ring_nf; rw [hD2]; ring
  have : (0 : ℝ) < 2 * a * a' + α * (a * b' + a' * b) + 2 * b * b' := by
    rw [key]; positivity
  exact_mod_cast this

/-! ### Small reflection subgroups -/

lemma isWgenI_fin_zero {S : Mat n} {χ : Fin 0 → Vec n} {M : Mat n} (h : IsWgenI S χ M) : M = 1 := by
  induction h with
  | one => rfl
  | mul i _ _ => exact i.elim0

lemma isWgenI_fin_one {S : Mat n} {χ : Fin 1 → Vec n} (hχ : bil S (χ 0) (χ 0) = 2) {M : Mat n}
    (h : IsWgenI S χ M) : M = 1 ∨ M = reflMat S (χ 0) := by
  induction h with
  | one => exact Or.inl rfl
  | @mul i M _ ih =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rcases ih with rfl | rfl
    · exact Or.inr (Matrix.mul_one _)
    · exact Or.inl (reflMat_mul_self hχ)

lemma bil_comb2 {S : Mat n} (hS : IsCartanLike S) (γ γ' : Vec n) (a b a' b' : ℤ) :
    bil S (a • γ + b • γ') (a' • γ + b' • γ') =
      a * a' * bil S γ γ + (a * b' + a' * b) * bil S γ γ' + b * b' * bil S γ' γ' := by
  have hc : bil S γ' γ = bil S γ γ' := bil_comm hS γ' γ
  have e : bil S (a • γ + b • γ') (a' • γ + b' • γ') =
      a * a' * bil S γ γ + a * b' * bil S γ γ' + b * a' * bil S γ' γ + b * b' * bil S γ' γ' := by
    simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]; ring
  rw [e, hc]; ring

/-! ### Lemma `nostuck` -/

/-- Inversion sets of elements of `W` are finite: `{u ∈ Δ⁺ : M u ≱ 0}` is finite. -/
lemma invW_finite {B : Mat n} (hB : IsSkew B) {M : Mat n} (hM : IsW (cartan B) M) :
    {u : Vec n | PosRoot B u ∧ ¬ Nonneg (M *ᵥ u)}.Finite := by
  have hS := isCartanLike_cartan hB
  induction hM with
  | one =>
    convert Set.finite_empty
    ext u; simp only [Set.mem_setOf_eq, one_mulVec, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun h => h.2
  | @mul i M hM ih =>
    obtain ⟨N, -, hNM, -⟩ := hM.exists_inv hS
    refine (ih.union (Set.finite_singleton (N *ᵥ simple i))).subset ?_
    rintro u ⟨hu, hneg⟩
    rw [← mulVec_mulVec] at hneg
    by_cases hMu : Nonneg (M *ᵥ u)
    · right
      have hroot : IsRealRoot (cartan B) (M *ᵥ u) := hM.isRealRoot hu.1
      have : M *ᵥ u = simple i := by
        by_contra hne
        exact hneg (reflSimple_nonneg_of_ne hB hroot hMu hne)
      show u = N *ᵥ simple i
      rw [← this, mulVec_mulVec, hNM, one_mulVec]
    · left; exact ⟨hu, hMu⟩

/-- For a positive system `P_φ = w₀Δ⁺` and `g ∈ W`, only finitely many `β ∈ P_φ` have
`g β ∉ P_φ`. -/
lemma posSys_inv_finite {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n}
    (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {g : Mat n} (hg : IsW (cartan B) g) :
    {β : Vec n | β ∈ PosSys B φ ∧ g *ᵥ β ∉ PosSys B φ}.Finite := by
  have hS := isCartanLike_cartan hB
  obtain ⟨N0, hN0, hN0w, hwN0⟩ := hw0.exists_inv hS
  have hh : IsW (cartan B) (N0 * g * w0) := (hN0.comp hg).comp hw0
  refine ((invW_finite hB hh).image (w0 *ᵥ ·)).subset ?_
  rintro β ⟨hβ, hgβ⟩
  rw [hP] at hβ hgβ
  obtain ⟨u, hu, rfl⟩ := hβ
  refine ⟨u, ⟨hu, fun hnn => hgβ ?_⟩, rfl⟩
  refine ⟨(N0 * g * w0) *ᵥ u, ⟨hh.isRealRoot hu.1, hnn⟩, ?_⟩
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hwN0, Matrix.one_mul]

/-- **Lemma `nostuck`.** -/
theorem nostuck {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
    (hfin : (InvSet B φ).Finite) {γ γ' : Vec n} (hγ : γ ∈ PosSys B φ) (hγ' : γ' ∈ PosSys B φ)
    (hne : γ ≠ γ') (hα : 0 < bil (cartan B) γ γ') :
    |ev φ γ - bil (cartan B) γ γ' * ev φ γ'| < ev φ γ ∨
      |ev φ γ' - bil (cartan B) γ γ' * ev φ γ| < ev φ γ' := by
  have hS := isCartanLike_cartan hB
  set S := cartan B
  set α := bil S γ γ'
  set h := ev φ γ
  set h' := ev φ γ'
  have hh : 0 < h := hγ.2
  have hh' : 0 < h' := hγ'.2
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have h1 : 2 * h ≤ α * h' := by
    rcases le_abs'.1 c1 with c | c <;> nlinarith [mul_pos hαR hh']
  have h2 : 2 * h' ≤ α * h := by
    rcases le_abs'.1 c2 with c | c <;> nlinarith [mul_pos hαR hh]
  have hα2 : 2 ≤ α := by
    have : (4 : ℝ) * (h * h') ≤ (α : ℝ) ^ 2 * (h * h') := by nlinarith
    have : (4 : ℝ) ≤ (α : ℝ) ^ 2 := le_of_mul_le_mul_right this (mul_pos hh hh')
    have : (2 : ℝ) ≤ α := by nlinarith
    exact_mod_cast this
  have hγroot := hγ.1
  have hγ'root := hγ'.1
  have hγ2 : bil S γ γ = 2 := hγroot.bil_self hS
  have hγ'2 : bil S γ' γ' = 2 := hγ'root.bil_self hS
  obtain ⟨w, hw, hwpos, hP⟩ := tits hB _ φ hgen hfin rfl
  rcases eq_or_lt_of_le hα2 with hα2 | hα3
  · -- `α = 2`: the roots `ω^k γ = γ + 2k(γ - γ')` all have height `φ(γ)`
    have hhh : h = h' := by
      have e : (α : ℝ) = 2 := by exact_mod_cast hα2.symm
      rw [e] at h1 h2; linarith
    set ω := reflMat S γ * reflMat S γ'
    set v := γ - γ'
    have hα' : bil S γ γ' = 2 := hα2.symm
    have hc : bil S γ' γ = 2 := by rw [bil_comm hS]; exact hα'
    have e1 : reflMat S γ' *ᵥ γ = γ - (2 : ℤ) • γ' := by rw [reflMat_mulVec, hc]
    have e2 : reflMat S γ' *ᵥ γ' = -γ' := reflMat_mulVec_self hγ'2
    have e3 : bil S γ (γ - (2 : ℤ) • γ') = -2 := by rw [bil_sub_smul_right, hγ2, hα']; norm_num
    have hωγ : ω *ᵥ γ = γ + (2 : ℤ) • v := by
      rw [show ω *ᵥ γ = reflMat S γ *ᵥ (reflMat S γ' *ᵥ γ) from (mulVec_mulVec _ _ _).symm, e1,
        reflMat_mulVec, e3]
      ext i; simp [v]; ring
    have hωγ' : ω *ᵥ γ' = γ' + (2 : ℤ) • v := by
      rw [show ω *ᵥ γ' = reflMat S γ *ᵥ (reflMat S γ' *ᵥ γ') from (mulVec_mulVec _ _ _).symm, e2,
        mulVec_neg, reflMat_mulVec, hα']
      ext i; simp [v]; ring
    have hωv : ω *ᵥ v = v := by
      rw [show v = γ - γ' from rfl, mulVec_sub, hωγ, hωγ']; abel
    have hpow : ∀ k : ℕ, (ω ^ k) *ᵥ γ = γ + ((2 * k : ℕ) : ℤ) • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, hωγ, hωv]
        ext i; simp; ring
    have hωW : IsW S ω := (hγroot.reflMat_isW hS).comp (hγ'root.reflMat_isW hS)
    have hωkW : ∀ k : ℕ, IsW S (ω ^ k) := by
      intro k; induction k with
      | zero => exact .one
      | succ k ih => rw [pow_succ]; exact ih.comp hωW
    have hv0 : v ≠ 0 := fun e => hne (sub_eq_zero.1 e)
    have hinj : Function.Injective fun k : ℕ => γ + ((2 * k : ℕ) : ℤ) • v := by
      intro k l hkl
      simp only [add_right_inj] at hkl
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra hc'; push Not at hc'; exact hv0 (funext hc')
      have := congrFun hkl i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have := mul_right_cancel₀ hi this
      omega
    have hfinite := finite_posSys_le hwpos hP h
    refine Set.infinite_range_of_injective hinj (hfinite.subset ?_)
    rintro _ ⟨k, rfl⟩
    have e : ev φ γ' = ev φ γ := hhh.symm
    have hev : ev φ (γ + ((2 * k : ℕ) : ℤ) • v) = h := by
      simp only [v, ev_add, ev_smul, sub_eq_add_neg, ev_neg, e]; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show IsRealRoot S (γ + ((2 * k : ℕ) : ℤ) • v)
      rw [← hpow]; exact (hωkW k).isRealRoot hγroot
    · show 0 < ev φ (γ + ((2 * k : ℕ) : ℤ) • v)
      rw [hev]; exact hh
    · show ev φ (γ + ((2 * k : ℕ) : ℤ) • v) ≤ h
      rw [hev]
  · -- `α ≥ 3`: `s_{γ'}` would have infinitely many inversions. The roots
    -- `β_k = d_{2k+1} γ - d_{2k} γ' = (s_γ s_{γ'})^k γ` are positive and `s_{γ'} β_k` is negative.
    have hα3' : 3 ≤ α := by omega
    set d := Kac.cheb α
    have hd : ∀ j, 0 ≤ d j ∧ d j ≤ d (j + 1) := Kac.cheb_nonneg (by omega)
    have hdrec : ∀ j, d (j + 2) = α * d (j + 1) - d j := fun j => rfl
    have hdA : ∀ j, α * d j < 2 * d (j + 1) := by
      intro j
      induction j with
      | zero => simp [d, Kac.cheb]
      | succ j ih =>
        rw [hdrec]
        have h1 := (hd (j + 1)).1
        have hα0 : (0 : ℤ) < α := by omega
        have h3 : 0 ≤ (α * α - 4) * d (j + 1) := mul_nonneg (by nlinarith) h1
        have e : α * (α * d (j + 1) - 2 * d j) =
            (α * α - 4) * d (j + 1) + 2 * (2 * d (j + 1) - α * d j) := by ring
        have h4 : 0 < α * (α * d (j + 1) - 2 * d j) := by rw [e]; linarith
        have h5 := pos_of_mul_pos_right h4 hα0.le
        linarith
    have hdstrict : ∀ j, d j < d (j + 1) := by
      intro j
      induction j with
      | zero => simp [d, Kac.cheb]
      | succ j ih => rw [hdrec]; nlinarith [(hd j).1, (hd (j + 1)).1]
    have hdmono : StrictMono d := strictMono_nat_of_lt_succ hdstrict
    have hc : bil S γ' γ = α := by rw [bil_comm hS]
    set β : ℕ → Vec n := fun k => d (2 * k + 1) • γ - d (2 * k) • γ'
    have hstep1 : ∀ k, reflMat S γ' *ᵥ β k = d (2 * k + 1) • γ - d (2 * k + 2) • γ' := by
      intro k
      have e : bil S γ' (β k) = d (2 * k + 1) * α - d (2 * k) * 2 := by
        simp only [β, bil, mulVec_sub, mulVec_smul, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        simp only [bil] at hc hγ'2; rw [hc, hγ'2]
      rw [reflMat_mulVec, e, hdrec]
      ext i; simp only [β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hstep2 : ∀ k, reflMat S γ *ᵥ (reflMat S γ' *ᵥ β k) = β (k + 1) := by
      intro k
      rw [hstep1]
      have e : bil S γ (d (2 * k + 1) • γ - d (2 * k + 2) • γ') =
          d (2 * k + 1) * 2 - d (2 * k + 2) * α := by
        simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        simp only [bil] at hγ2; rw [hγ2]; rfl
      rw [reflMat_mulVec, e]
      have e3 : d (2 * k + 2 + 1) = α * d (2 * k + 2) - d (2 * k + 1) := hdrec (2 * k + 1)
      ext i; simp only [β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, e3]; ring
    have hβroot : ∀ k, IsRealRoot S (β k) := by
      intro k
      induction k with
      | zero =>
        have : β 0 = γ := by ext i; simp [β, d, Kac.cheb]
        rw [this]; exact hγroot
      | succ k ih =>
        rw [← hstep2]
        exact (hγroot.reflMat_isW hS).isRealRoot ((hγ'root.reflMat_isW hS).isRealRoot ih)
    have hevβ : ∀ k, ev φ (β k) = d (2 * k + 1) * h - d (2 * k) * h' := by
      intro k; simp only [β, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
    have hevβ' : ∀ k, ev φ (reflMat S γ' *ᵥ β k) = d (2 * k + 1) * h - d (2 * k + 2) * h' := by
      intro k; rw [hstep1]; simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
    have hαR' : (0 : ℝ) < α := by exact_mod_cast (show (0 : ℤ) < α by omega)
    have hpos : ∀ k, β k ∈ PosSys B φ := by
      intro k
      refine ⟨hβroot k, ?_⟩
      rw [hevβ]
      have hA : (α : ℝ) * d (2 * k) < 2 * d (2 * k + 1) := by exact_mod_cast hdA (2 * k)
      have hd0 : (0 : ℝ) ≤ d (2 * k) := by exact_mod_cast (hd (2 * k)).1
      have p1 := mul_le_mul_of_nonneg_left h2 hd0
      have p2 := mul_lt_mul_of_pos_right hA hh
      nlinarith
    have hneg : ∀ k, reflMat S γ' *ᵥ β k ∉ PosSys B φ := by
      intro k hk
      have h3 := hk.2
      rw [hevβ'] at h3
      have hA : (α : ℝ) * d (2 * k + 1) < 2 * d (2 * k + 2) := by exact_mod_cast hdA (2 * k + 1)
      have hd0 : (0 : ℝ) ≤ d (2 * k + 1) := by exact_mod_cast (hd (2 * k + 1)).1
      have p1 := mul_le_mul_of_nonneg_left h1 hd0
      have p2 := mul_lt_mul_of_pos_right hA hh'
      nlinarith
    -- `γ`, `γ'` are linearly independent, so `k ↦ β k` is injective
    have hindep : ∀ a b : ℤ, a • γ = b • γ' → a = 0 := by
      intro a b hab
      have e1 : a * bil S γ γ = b * bil S γ γ' := by
        have := congrArg (bil S γ) hab
        simpa only [bil, mulVec_smul, dotProduct_smul, smul_eq_mul] using this
      have e2 : a * bil S γ' γ = b * bil S γ' γ' := by
        have := congrArg (bil S γ') hab
        simpa only [bil, mulVec_smul, dotProduct_smul, smul_eq_mul] using this
      rw [hγ2] at e1
      rw [hc, hγ'2] at e2
      have e3 : (α * α - 4) * a = 0 := by linear_combination α * e2 - 2 * e1
      rcases mul_eq_zero.1 e3 with h0 | h0
      · nlinarith
      · exact h0
    have hinj : Function.Injective β := by
      intro k m hkm
      have : (d (2 * k + 1) - d (2 * m + 1)) • γ = (d (2 * k) - d (2 * m)) • γ' := by
        ext i
        have e := congrFun hkm i
        simp only [β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
        linear_combination e
      have h0 := hindep _ _ this
      have := hdmono.injective (show d (2 * k + 1) = d (2 * m + 1) by omega)
      omega
    exact Set.infinite_range_of_injective hinj ((posSys_inv_finite hB hw hP
      (hγ'root.reflMat_isW hS)).subset (by rintro _ ⟨k, rfl⟩; exact ⟨hpos k, hneg k⟩))

end QuiverMutation
