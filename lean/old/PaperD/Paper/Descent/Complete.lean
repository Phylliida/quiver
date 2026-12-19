import QuiverMutation.Paper.Descent.NegW
import QuiverMutation.Paper.Cert.Certificate
import QuiverMutation.DyadicDescent.Gap
import QuiverMutation.DyadicDescent.Route
import QuiverMutation.Comb.DualSign

/-!
# Paper §5.3: success when the heights are positive on a frame

* `HypH`: Hypothesis (H): `U` has a frame `(E, L)` and `w = ψL` or `w = -ψL` with `ψ > 0` (real);
* `lemma_5_9` (gap), `lemma_5_10` (route), from the library `strict_gap`, `route_lemma`;
* `thm_5_11` (completeness), `prop_5_12` (endpoint).
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-! ### Real roots of an Euler matrix and positive functionals -/

section Roots

variable {E : Mat n} (hE : IsEuler E)
include hE

lemma ev_ne_zero_of_root {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i) {r : Vec n}
    (hr : IsRealRoot (E + Eᵀ) r) : ev ψ r ≠ 0 := by
  have hs := realRoot_sign hE hr
  have hne : r ≠ 0 := by
    intro h0; apply hs.2; subst h0; exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  rcases hs.1 with h | h
  · exact ne_of_gt (ev_pos_of_nonneg hψ h hne)
  · have : Nonneg (-r) := fun i => by simp only [Pi.neg_apply]; linarith [h i]
    have := ev_pos_of_nonneg hψ this (neg_ne_zero.2 hne)
    rw [ev_neg] at this; linarith

lemma ev_pos_of_root {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i) {r : Vec n}
    (hr : IsRealRoot (E + Eᵀ) r) (hn : Nonneg r) : 0 < ev ψ r := by
  have hne : r ≠ 0 := by
    intro h0; have := (realRoot_sign hE hr).2; apply this; subst h0
    exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  exact ev_pos_of_nonneg hψ hn hne

lemma nonneg_of_ev_pos' {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i) {r : Vec n}
    (hr : IsRealRoot (E + Eᵀ) r) (hpos : 0 < ev ψ r) : Nonneg r := by
  rcases (realRoot_sign hE hr).1 with h | h
  · exact h
  · exfalso
    have : Nonneg (-r) := fun i => by simp only [Pi.neg_apply]; linarith [h i]
    by_cases h0 : -r = 0
    · have : r = 0 := neg_eq_zero.1 h0
      subst this; simp [ev] at hpos
    · have := ev_pos_of_nonneg hψ this h0
      rw [ev_neg] at this; linarith

/-- **Lemma 5.9** (`lem:gapR`, gap). Let `u, v` be linearly independent positive real roots of `E` with
`c = (u, v)_E > 0`, `ψ > 0`, `a = ψ(u)`, `b = ψ(v)`. Then `a² + b² > c a b`; in particular `a ≠ b`.
(For `c = 1`, `a ≠ b` does not follow from the inequality; it holds since `v - u = s_u(v)` is a real root.) -/
theorem lemma_5_9 {u v : Vec n} (hu : IsRealRoot (E + Eᵀ) u) (hv : IsRealRoot (E + Eᵀ) v)
    (hup : Nonneg u) (hvp : Nonneg v) (hind : LinearIndependent ℤ ![u, v]) {ψ : Fin n → ℝ}
    (hψ : ∀ i, 0 < ψ i) (hc : 0 < pair E u v) :
    (pair E u v : ℝ) * ev ψ u * ev ψ v < ev ψ u ^ 2 + ev ψ v ^ 2 ∧ ev ψ u ≠ ev ψ v := by
  have hS : IsCartanLike (E + Eᵀ) := hE.cartanLike
  have hu' : IsRealRoot (cartan (Eᵀ - E)) u := by rw [hE.cartan_eq]; exact hu
  have hv' : IsRealRoot (cartan (Eᵀ - E)) v := by rw [hE.cartan_eq]; exact hv
  have hbil : bil (cartan (Eᵀ - E)) u v = pair E u v := by rw [hE.cartan_eq]; rfl
  have hA := ev_pos_of_root hE hψ hu hup
  have hB := ev_pos_of_root hE hψ hv hvp
  have hind' : ∀ a b : ℤ, a • v + b • u = 0 → b = 0 := by
    intro a b h
    have := (LinearIndependent.pair_iff.1 hind) b a (by rw [add_comm]; exact h)
    exact this.1
  have hgap := QuiverMutation.DyadicDescent.strict_gap hE.skew hu' hv' hψ hA hB (by rw [hbil]; exact hc)
    hind'
  rw [hbil] at hgap
  refine ⟨hgap, fun hab => ?_⟩
  by_cases hc1 : pair E u v = 1
  · -- `v - u = s_u(v)` is a real root, so its `ψ`-value is not `0`
    have hw : IsRealRoot (E + Eᵀ) (v - u) := by
      have := (hu.reflMat_isW hS).isRealRoot hv
      rw [reflMat_mulVec] at this
      rwa [show bil (E + Eᵀ) u v = 1 from hc1, one_smul] at this
    have := ev_ne_zero_of_root hE hψ hw
    rw [sub_eq_add_neg, ev_add, ev_neg, hab] at this
    exact this (by ring)
  · have hc2 : (2 : ℝ) ≤ pair E u v := by
      have : 2 ≤ pair E u v := by omega
      exact_mod_cast this
    rw [hab] at hgap
    nlinarith [sq_nonneg (ev ψ v), mul_pos hB hB]

omit hE in
/-- In a family with upper unitriangular χ-matrix, two distinct members are linearly independent. -/
lemma linIndep_of_gram {U : Mat n} {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) {a b : Fin n}
    (hab : a ≠ b) : LinearIndependent ℤ ![F a, F b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : ∀ x, chi U (s • F a + t • F b) x = 0 := by intro x; rw [hst]; simp [chi]
  have h2 : ∀ x, chi U x (s • F a + t • F b) = 0 := by intro x; rw [hst]; simp [chi]
  have haa : chi U (F a) (F a) = 1 := hF.diag a
  have hbb : chi U (F b) (F b) = 1 := hF.diag b
  rcases lt_or_gt_of_ne hab with h | h
  · have hba : chi U (F b) (F a) = 0 := hF.lower b a h
    have e1 := h1 (F a)
    rw [chi_add_left, chi_smul_left, chi_smul_left, haa, hba] at e1
    have hs : s = 0 := by linarith
    have e2 := h1 (F b)
    rw [chi_add_left, chi_smul_left, chi_smul_left, hbb, hs] at e2
    exact ⟨hs, by linarith⟩
  · have hab' : chi U (F a) (F b) = 0 := hF.lower a b h
    have e1 := h1 (F b)
    rw [chi_add_left, chi_smul_left, chi_smul_left, hbb, hab'] at e1
    have ht : t = 0 := by linarith
    have e2 := h1 (F a)
    rw [chi_add_left, chi_smul_left, chi_smul_left, haa, ht] at e2
    exact ⟨by linarith, ht⟩

/-- **Lemma 5.10** (`lem:route`). Let `γ_1, …, γ_n` be positive real roots of `E` (a basis of `ℤⁿ`, which is
implied by the next hypothesis) with `(χ_E(γ_p, γ_q))` upper unitriangular, let `i < k < j` with
`χ_E(γ_i, γ_j) > 0`, and let `γ` be the one of `γ_i, γ_j` with the smaller `ψ`-value (they differ).
Then `(γ, γ_k)_E ≥ 0`. -/
theorem lemma_5_10 {γ : Fin n → Vec n} (hroot : ∀ a, IsRealRoot (E + Eᵀ) (γ a))
    (hpos : ∀ a, Nonneg (γ a)) (hgram : IsUnitri (gram E γ)) {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i)
    {i k j : Fin n} (hik : i < k) (hkj : k < j) (hc : 0 < chi E (γ i) (γ j)) :
    ev ψ (γ i) ≠ ev ψ (γ j) ∧
      (ev ψ (γ i) < ev ψ (γ j) → 0 ≤ pair E (γ i) (γ k)) ∧
      (ev ψ (γ j) < ev ψ (γ i) → 0 ≤ pair E (γ j) (γ k)) := by
  have hroot' : ∀ a, IsRealRoot (cartan (Eᵀ - E)) (γ a) := fun a => by rw [hE.cartan_eq]; exact hroot a
  have hgram' : IsUnitri (Matrix.of fun a b => bil (companion (Eᵀ - E)) (γ a) (γ b)) := by
    rw [hE.companion_eq]; exact hgram
  have hc' : 0 < bil (companion (Eᵀ - E)) (γ i) (γ j) := by rw [hE.companion_eq]; exact hc
  obtain ⟨r1, r2⟩ := QuiverMutation.DyadicDescent.route_lemma hE.skew hE.upper hroot' hpos hgram' hψ
    hik hkj hc'
  rw [hE.companion_eq] at r1 r2
  have hij : i < j := lt_trans hik hkj
  have hpij : pair E (γ i) (γ j) = chi E (γ i) (γ j) := by
    rw [pair_eq_chi_add]; have := hgram.lower j i hij; simp only [gram_apply] at this; rw [this]; ring
  refine ⟨(lemma_5_9 hE (hroot i) (hroot j) (hpos i) (hpos j)
      (linIndep_of_gram hgram (ne_of_lt hij)) hψ (by rw [hpij]; exact hc)).2,
    fun h => ?_, fun h => ?_⟩
  · have := r1 h
    rw [pair_eq_chi_add]
    have := hgram.lower k i hik; simp only [gram_apply] at this; rw [this]
    simp only [bil] at *; unfold chi; linarith
  · have := r2 h
    rw [pair_eq_chi_add]
    have := hgram.lower j k hkj; simp only [gram_apply] at this; rw [this]
    simp only [bil] at *; unfold chi; linarith

end Roots

/-! ### The endpoint lemma (matrix part) -/

/-- If `V = Rᵀ A R` with `A`, `V` upper unitriangular, `V` obtuse, `R ≥ 0` invertible, then `R` is a
permutation matrix (the argument of Proposition 5.12: `A⁻¹ = R V⁻¹ Rᵀ`, `V⁻¹ ≥ 0` with unit diagonal). -/
theorem perm_of_nonneg {A V R : Mat n} (hAu : IsUnitri A) (hVu : IsUnitri V)
    (hVob : ∀ a b, a < b → V a b ≤ 0) (hVR : V = Rᵀ * A * R) (hdR : IsUnit R.det)
    (hR0 : ∀ i a, 0 ≤ R i a) : ∃ σ : Equiv.Perm (Fin n), ∀ i a, R i a = if i = σ a then 1 else 0 := by
  have hdV : IsUnit V.det := by rw [det_eq_one_of_unitri hVu]; exact isUnit_one
  set X := V⁻¹
  have hVX : V * X = 1 := mul_nonsing_inv V hdV
  have hX0 : ∀ a b, 0 ≤ X a b := fun a b => unitri_block_inv_nonneg hVu hVX a b
    (fun c d _ hcd _ => hVob c d hcd)
  have hXd : ∀ a, X a a = 1 := unitri_inv_diag hVu hVX
  have hRXR : A * (R * X * Rᵀ) = 1 := by
    have h1 : Rᵀ * (A * (R * X * Rᵀ)) = Rᵀ := by
      calc Rᵀ * (A * (R * X * Rᵀ)) = (Rᵀ * A * R) * X * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = Rᵀ := by rw [← hVR, hVX, Matrix.one_mul]
    have hdRt : IsUnit Rᵀ.det := by rw [det_transpose]; exact hdR
    calc A * (R * X * Rᵀ) = (Rᵀ)⁻¹ * (Rᵀ * (A * (R * X * Rᵀ))) := by
          rw [← Matrix.mul_assoc (Rᵀ)⁻¹ Rᵀ, nonsing_inv_mul _ hdRt, Matrix.one_mul]
      _ = 1 := by rw [h1, nonsing_inv_mul _ hdRt]
  have hYd : ∀ i, (R * X * Rᵀ) i i = 1 := fun i => unitri_inv_diag hAu hRXR i
  have hrow : ∀ i, ∑ k, R i k * R i k ≤ 1 := by
    intro i
    have := hYd i
    simp only [mul_apply, transpose_apply] at this
    rw [← this]
    calc ∑ k, R i k * R i k = ∑ k, R i k * X k k * R i k := by
          refine Finset.sum_congr rfl fun k _ => ?_; rw [hXd]; ring
      _ ≤ ∑ l, (∑ k, R i k * X k l) * R i l := by
          apply Finset.sum_le_sum
          intro l _
          rw [Finset.sum_mul]
          have : R i l * X l l * R i l = (fun k => R i k * X k l * R i l) l := rfl
          rw [this]
          exact Finset.single_le_sum (f := fun k => R i k * X k l * R i l)
            (fun k _ => mul_nonneg (mul_nonneg (hR0 i k) (hX0 k l)) (hR0 i l)) (Finset.mem_univ l)
  have hrow1 : ∀ i, ∃ k, R i k = 1 ∧ ∀ k', k' ≠ k → R i k' = 0 := by
    intro i
    have hnz : ∃ k, R i k ≠ 0 := by
      by_contra h; push Not at h
      exact hdR.ne_zero (det_eq_zero_of_row_eq_zero i h)
    obtain ⟨k, hk⟩ := hnz
    have hsq : ∀ k', R i k' * R i k' ≤ ∑ j, R i j * R i j := fun k' =>
      Finset.single_le_sum (f := fun j => R i j * R i j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ k')
    have hk1 : R i k = 1 := by
      have h1 := hsq k; have h2 := hrow i; have h3 := hR0 i k
      have h4 : 1 ≤ R i k := by omega
      nlinarith
    refine ⟨k, hk1, fun k' hk' => ?_⟩
    by_contra hne
    have h2 : R i k * R i k + R i k' * R i k' ≤ ∑ j, R i j * R i j := by
      rw [← Finset.sum_pair (f := fun j => R i j * R i j) (Ne.symm hk')]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun j _ _ => mul_self_nonneg _)
    have := hrow i
    have h3 : 0 < R i k' * R i k' := mul_self_pos.2 hne
    nlinarith
  choose π hπ1 hπ0 using hrow1
  have hπinj : Function.Injective π := by
    intro i j hij
    by_contra hne
    apply hdR.ne_zero
    apply det_zero_of_row_eq hne
    funext k
    by_cases hk : k = π i
    · rw [hk, hπ1 i, hij, hπ1 j]
    · rw [hπ0 i k hk, hπ0 j k (by rw [← hij]; exact hk)]
  set σ := (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj)).symm
  have hπσ : ∀ a, π (σ a) = a := fun a => (Equiv.ofBijective π _).apply_symm_apply a
  have hσπ : ∀ i, σ (π i) = i := fun i => (Equiv.ofBijective π _).symm_apply_apply i
  refine ⟨σ, fun i a => ?_⟩
  split_ifs with h
  · rw [h]; have := hπ1 (σ a); rwa [hπσ] at this
  · apply hπ0
    intro ha; apply h; rw [ha, hσπ]

/-! ### Hypothesis (H) -/

/-- **Hypothesis (H)**: `U` has a frame `(E, L)`, and `w = ψL` or `w = -ψL` for a real row `ψ` all of whose
entries are positive. -/
def HypH (U : Mat n) (w : Vec n) : Prop :=
  ∃ (E L : Mat n) (ψ : Fin n → ℝ), IsFrame U E L ∧ (∀ i, 0 < ψ i) ∧
    ((∀ j, (w j : ℝ) = ev ψ (col L j)) ∨ (∀ j, (w j : ℝ) = -ev ψ (col L j)))

section H

variable {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} (hU : IsUnitri U) (hfr : IsFrame U E L)
  (hψ : ∀ i, 0 < ψ i) (hwψ : ∀ j, (w j : ℝ) = ev ψ (col L j))

include hwψ in
/-- `h(v) = w v = ψ(ι v)` with `ι v = L v`. -/
lemma ht_eq_ev (v : Vec n) : ((w ⬝ᵥ v : ℤ) : ℝ) = ev ψ (L *ᵥ v) := by
  rw [← ev_precomp]
  simp only [ev, precomp, dotProduct, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hwψ j, col_eq_mulVec]; rfl

include hfr hψ hwψ in
lemma w_ne_zero : ∀ ℓ, w ℓ ≠ 0 := by
  intro ℓ h
  have := ev_ne_zero_of_root hfr.1 hψ (hfr.2.2 ℓ)
  rw [← hwψ ℓ, h] at this; simp at this

include hfr in
lemma pair_L (x y : Vec n) : pair E (L *ᵥ x) (L *ᵥ y) = pair U x y := by
  have hiso := frame_iso hfr
  show bil (E + Eᵀ) (L *ᵥ x) (L *ᵥ y) = bil (U + Uᵀ) x y
  rw [bil_mulVec_mulVec, hiso]

include hfr in
lemma chi_L (x y : Vec n) : chi E (L *ᵥ x) (L *ᵥ y) = chi U x y := by
  obtain ⟨-, hUL, -⟩ := hfr
  show bil E (L *ᵥ x) (L *ᵥ y) = bil U x y
  rw [bil_mulVec_mulVec, ← hUL]

include hfr in
/-- `L` maps real roots of `U` to real roots of `E`. -/
lemma root_L {x : Vec n} (hx : IsRealRoot (U + Uᵀ) x) : IsRealRoot (E + Eᵀ) (L *ᵥ x) := by
  have hiso := frame_iso hfr
  have hS := hfr.1.cartanLike
  induction hx with
  | simple i => rw [← col_eq_mulVec]; exact hfr.2.2 i
  | @reflect i x hx ih =>
    have e : L *ᵥ (reflMat (U + Uᵀ) (simple i) *ᵥ x) =
        reflMat (E + Eᵀ) (L *ᵥ simple i) *ᵥ (L *ᵥ x) := by
      rw [reflMat_mulVec, reflMat_mulVec, mulVec_sub, mulVec_smul, ← hiso, ← bil_mulVec_mulVec]
    rw [e]
    have hr : IsRealRoot (E + Eᵀ) (L *ᵥ simple i) := by rw [← col_eq_mulVec]; exact hfr.2.2 i
    exact (hr.reflMat_isW hS).isRealRoot ih

include hU hfr in
lemma L_injective {x : Vec n} (h : L *ᵥ x = 0) : x = 0 := by
  have hd := hfr.det_unit hU
  have : L⁻¹ *ᵥ (L *ᵥ x) = x := by rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  rw [← this, h, mulVec_zero]

include hU hfr hψ hwψ in
/-- **Validity (5.2)** along the run: every `ι(v_ℓ) = L v_ℓ` is a positive real root of `E`. -/
theorem valid_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) :
    ∀ ℓ, IsRealRoot (E + Eᵀ) (L *ᵥ st.v ℓ) ∧ Nonneg (L *ᵥ st.v ℓ) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hF : Relation.ReflTransGen (DStep U) simple (famOf st) := by
    have := reach_dstep hw hc
    cases c with
    | choose st0 => cases hst; exact this
    | sweep st0 t g => cases hst; exact this
    | done => cases hst
    | fail => cases hst
  have hI := (descent_inv hU hF).2
  have hpos := (reach_inv hU hw hc hst).1
  intro ℓ
  have hr : IsRealRoot (U + Uᵀ) (st.v ℓ) := by rw [← famOf_pos]; exact hI.root _
  have hrE := root_L hfr hr
  refine ⟨hrE, nonneg_of_ev_pos' hfr.1 hψ hrE ?_⟩
  rw [← ht_eq_ev hwψ]; exact_mod_cast hpos ℓ

include hU hfr hψ hwψ in
/-- On a reached state, two distinct labels with positive contact pass the test (5.1) and have different
heights (Lemma 5.9). -/
theorem gap_of_reach {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    {a b : Fin n} (hab : a ≠ b) (hcon : 0 < st.con U a b) :
    st.ht w a ≠ st.ht w b ∧ st.con U a b * st.ht w a * st.ht w b < st.ht w a ^ 2 + st.ht w b ^ 2 := by
  have hw := w_ne_zero hfr hψ hwψ
  have hval := valid_of_reach hU hfr hψ hwψ hc hst
  have hF : Relation.ReflTransGen (DStep U) simple (famOf st) := by
    have := reach_dstep hw hc
    cases c with
    | choose st0 => cases hst; exact this
    | sweep st0 t g => cases hst; exact this
    | done => cases hst
    | fail => cases hst
  have hgram := (descent_inv hU hF).1
  have hpab : st.pos a ≠ st.pos b := fun e => hab (st.slot.symm.injective e)
  have hli := linIndep_of_gram hgram hpab
  rw [famOf_pos, famOf_pos] at hli
  have hliL : LinearIndependent ℤ ![L *ᵥ st.v a, L *ᵥ st.v b] := by
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro s t hst'
    apply hli s t
    apply L_injective hU hfr
    rw [mulVec_add, mulVec_smul, mulVec_smul]; exact hst'
  have hpairL : pair E (L *ᵥ st.v a) (L *ᵥ st.v b) = st.con U a b := pair_L hfr _ _
  obtain ⟨h1, h2⟩ := lemma_5_9 hfr.1 (hval a).1 (hval b).1 (hval a).2 (hval b).2 hliL hψ
    (by rw [hpairL]; exact hcon)
  rw [hpairL] at h1
  rw [← ht_eq_ev hwψ, ← ht_eq_ev hwψ] at h1 h2
  refine ⟨fun e => h2 (by unfold DState.ht at e; rw [e]), ?_⟩
  have : ((st.con U a b * st.ht w a * st.ht w b : ℤ) : ℝ) < ((st.ht w a ^ 2 + st.ht w b ^ 2 : ℤ) : ℝ) := by
    push_cast; exact h1
  exact_mod_cast this

lemma famOf_reach {c : Cfg n} (hw : ∀ ℓ, w ℓ ≠ 0) (hc : Reach U w c) {st : DState n}
    (hst : c.state = some st) : Relation.ReflTransGen (DStep U) simple (famOf st) := by
  have := reach_dstep hw hc
  cases c with
  | choose st0 => cases hst; exact this
  | sweep st0 t g => cases hst; exact this
  | done => cases hst
  | fail => cases hst

lemma posZ_lt_iff (st : DState n) (a b : Fin n) : posZ st a < posZ st b ↔ st.pos a < st.pos b := by
  unfold posZ; rw [Fin.lt_def]; exact Int.ofNat_lt

include hU hfr hψ hwψ in
/-- The route lemma at the start of a sweep: the traveller has contact `≥ 0` with every label strictly between
it and the goal. -/
theorem route_start {st0 : DState n} (hr : Reach U w (.choose st0)) {x y : Fin n}
    (hch : Chosen U w st0 x y) (hxy : st0.ht w x ≠ st0.ht w y) {z : Fin n}
    (hb : Between st0 (trav w st0 x y) (goalL w st0 x y) z) :
    0 ≤ st0.con U (trav w st0 x y) z := by
  have hw := w_ne_zero hfr hψ hwψ
  have hval := valid_of_reach hU hfr hψ hwψ hr rfl
  have hgramU := (descent_inv hU (famOf_reach hw hr rfl)).1
  set γ : Fin n → Vec n := fun a => L *ᵥ famOf st0 a
  have hγ : ∀ ℓ, γ (st0.pos ℓ) = L *ᵥ st0.v ℓ := fun ℓ => by simp [γ, famOf_pos]
  have hroot : ∀ a, IsRealRoot (E + Eᵀ) (γ a) := fun a => by
    simp only [γ, famOf]; exact (hval _).1
  have hpos : ∀ a, Nonneg (γ a) := fun a => by simp only [γ, famOf]; exact (hval _).2
  have hgram : IsUnitri (gram E γ) := by
    have : gram E γ = gram U (famOf st0) := by ext a b; simp only [gram_apply, γ, chi_L hfr]
    rw [this]; exact hgramU
  have hev : ∀ ℓ, ev ψ (γ (st0.pos ℓ)) = st0.ht w ℓ := fun ℓ => by rw [hγ, ← ht_eq_ev hwψ]; rfl
  have hcxy : 0 < st0.con U (trav w st0 x y) (goalL w st0 x y) := by
    rcases trav_cases (w := w) st0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hch.1.2
    · rw [con_comm]; exact hch.1.2
  have hlt := ht_trav_lt hxy
  set t := trav w st0 x y
  set g := goalL w st0 x y
  have hpg : ∀ a b : Fin n, st0.pos a < st0.pos b →
      chi E (γ (st0.pos a)) (γ (st0.pos b)) = st0.con U a b := by
    intro a b hab
    rw [hγ, hγ, chi_L hfr]
    unfold DState.con
    rw [pair_eq_chi_add]
    have := hgramU.lower (st0.pos b) (st0.pos a) hab
    simp only [gram_apply, famOf_pos] at this
    rw [this]; ring
  have hpz : ∀ a, pair E (γ (st0.pos a)) (γ (st0.pos z)) = st0.con U a z := by
    intro a; rw [hγ, hγ, pair_L hfr]; rfl
  unfold Between at hb
  rw [posZ_lt_iff, posZ_lt_iff, posZ_lt_iff, posZ_lt_iff] at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨-, r1, -⟩ := lemma_5_10 hfr.1 hroot hpos hgram hψ h1 h2 (by rw [hpg t g (lt_trans h1 h2)]; exact hcxy)
    have := r1 (by rw [hev, hev]; exact_mod_cast hlt)
    rwa [hpz] at this
  · obtain ⟨-, -, r2⟩ := lemma_5_10 hfr.1 hroot hpos hgram hψ h1 h2
      (by rw [hpg g t (lt_trans h1 h2), con_comm]; exact hcxy)
    have := r2 (by rw [hev, hev]; exact_mod_cast hlt)
    rwa [hpz] at this

omit hU hfr hψ hwψ in
lemma cand_nonneg {a b c : ℤ} (ha : 0 < a) (hg : gapOK a b c) :
    (IsDiv a b c → 0 ≤ (a / (b - a) + 1) * a - a / (b - a) * b ∧
      0 ≤ (a / (b - a) + 1) * b - (a / (b - a) + 2) * a) ∧
    (¬ IsDiv a b c → 0 ≤ eta a b c * (b - c * a)) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have hab := hg.1
    have h := Int.ediv_add_emod a (b - a)
    have hm0 : 0 ≤ a % (b - a) := Int.emod_nonneg _ (by omega)
    have hm1 : a % (b - a) < b - a := Int.emod_lt_of_pos _ (by omega)
    constructor <;> nlinarith
  · unfold eta; split_ifs with h
    · omega
    · push Not at h; nlinarith

include hU hfr hψ hwψ in
/-- On a reached state, a crossing of two neighbours with positive contact never fails. -/
theorem crossing_ok {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    {t z : Fin n} (htz : t ≠ z)
    (hadj : (st.pos z).val = (st.pos t).val + 1 ∨ (st.pos t).val = (st.pos z).val + 1)
    (hcon : 0 < st.con U t z) : crossing U w st t z = some (crossCand U w st t z) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hposst := (reach_inv hU hw hc hst).1
  have huv : crossU w st t z ≠ crossV w st t z := crossU_ne_crossV w st htz
  have hcuv : 0 < st.con U (crossU w st t z) (crossV w st t z) := by rw [con_crossUV]; exact hcon
  obtain ⟨hne, hgap⟩ := gap_of_reach hU hfr hψ hwψ hc hst huv hcuv
  have hle := ht_crossU_le w st (p := t) (q := z)
  have hg : gapOK (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z)) := ⟨lt_of_le_of_ne hle hne, hgap⟩
  -- the candidate vectors are real roots, so their heights are not `0`
  have hF := (famOf_reach hw hc hst).trans (dstep_crossCand st htz hadj hg)
  have hI := (descent_inv hU hF).2
  have hne0 : ∀ ℓ, (crossCand U w st t z).ht w ℓ ≠ 0 := by
    intro ℓ h0
    have hr : IsRealRoot (U + Uᵀ) ((crossCand U w st t z).v ℓ) := by rw [← famOf_pos]; exact hI.root _
    have := ev_ne_zero_of_root hfr.1 hψ (root_L hfr hr)
    rw [← ht_eq_ev hwψ] at this
    exact this (by unfold DState.ht at h0; rw [h0]; simp)
  obtain ⟨hD, hR, -⟩ := crossVecs_heights (U := U) (w := w) (st := st) huv
  obtain ⟨N1, N2⟩ := cand_nonneg (hposst _) hg
  have hu0 : 0 ≤ (crossCand U w st t z).ht w (crossU w st t z) := by
    show 0 ≤ w ⬝ᵥ crossVecs U w st _ _ _
    by_cases hd : IsDiv (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z))
    · rw [(hD hd).1]; exact (N1 hd).1
    · rw [(hR hd).1]; exact le_of_lt (hposst _)
  have hv0 : 0 ≤ (crossCand U w st t z).ht w (crossV w st t z) := by
    show 0 ≤ w ⬝ᵥ crossVecs U w st _ _ _
    by_cases hd : IsDiv (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z))
    · rw [(hD hd).2]; exact (N1 hd).2
    · rw [(hR hd).2]; exact N2 hd
  unfold crossing
  rw [if_pos hg, if_pos ⟨lt_of_le_of_ne hu0 (Ne.symm (hne0 _)), lt_of_le_of_ne hv0 (Ne.symm (hne0 _))⟩]

include hU hfr hψ hwψ in
/-- Under (H) with `w = ψL`, no configuration of the run is `fail`. -/
theorem no_fail {c : Cfg n} (hc : Reach U w c) : c ≠ .fail := by
  have hw := w_ne_zero hfr hψ hwψ
  induction hc with
  | refl => simp [initCfg]
  | @tail c c' hr hs ih =>
    obtain ⟨e, hs⟩ := hs
    cases hs with
    | stop => simp
    | start => simp
    | complete => simp
    | moveNext => simp
    | moveStop => simp
    | startFail st x y hch heq =>
      exact absurd heq (gap_of_reach hU hfr hψ hwψ hr rfl hch.x_ne hch.1.2).1
    | moveFail st t g hm =>
      exfalso
      obtain ⟨s, m, k, hrc⟩ := reach_runC hr
      obtain ⟨st0, x, y, stb, blk, hr0, -, -, -, -, hch, hxy, rfl, rfl, hp, -⟩ := goodC_run hU hw hrc
      have hpos0 := (reach_inv hU hw hr0 rfl).1
      have hI := sinv_path hch hxy hpos0 hp
      rcases moveRes_cases hm with ⟨-, h1⟩ | ⟨hg, h1⟩
      · cases h1
      obtain ⟨hlen1, hz0, hzt, hnp, hzs⟩ := hI.next hg
      have hvz := hI.unp _ hzt hnp
      have hcon : st.con U (trav w st0 x y) (st.slot (nbSlot (st.pos (trav w st0 x y))
          (st0.pos (goalL w st0 x y)))) = st0.con U (trav w st0 x y)
          (st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y)))) := by
        simp only [DState.con, hI.vt, hvz]
      rcases h1 with ⟨hneg, -⟩ | ⟨-, h2⟩ | ⟨hc, ⟨hcr, -⟩ | ⟨st'', -, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩
      · -- a negative contact: impossible by the route lemma
        rw [hcon] at hneg
        by_cases hzg : st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y))) =
            goalL w st0 x y
        · rw [hzg] at hneg
          have : 0 < st0.con U (trav w st0 x y) (goalL w st0 x y) := by
            rcases trav_cases (w := w) st0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
            · exact hch.1.2
            · rw [con_comm]; exact hch.1.2
          omega
        · have hb := between_of_next (trav_ne_goal hxy) hz0 hlen1 hzg
          have := route_start hU hfr hψ hwψ hr0 hch hxy hb
          omega
      · cases h2
      · -- a failing crossing: impossible
        have hz : st.pos (st.slot (nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y)))) =
            nbSlot (st.pos (trav w st0 x y)) (st0.pos (goalL w st0 x y)) := by simp
        have hadj := nbSlot_adj hg
        rw [← hz] at hadj
        rw [crossing_ok hU hfr hψ hwψ hr rfl (nb_ne hg) hadj hc] at hcr
        cases hcr
      · cases h2
      · cases h2

include hU hfr hψ hwψ in
/-- The case `w = ψL` of Theorem 5.11. -/
theorem complete_pos : ¬ Fails U w ∧ ∃ W, Outputs U w W ∧ IsObtuse (Wᵀ * U * W) := by
  have hw := w_ne_zero hfr hψ hwψ
  have hnf : ¬ Fails U w := fun h => no_fail hU hfr hψ hwψ h rfl
  refine ⟨hnf, ?_⟩
  rcases terminates hU hw with ⟨W, hW⟩ | h
  · exact ⟨W, hW, (prop_5_4 hU hw hW).1⟩
  · exact absurd h hnf

include hU hfr hψ hwψ in
/-- **Proposition 5.12** (`prop:endpoint`), with `w = ψL` (the paper's normalization after (H)). The output
`W` satisfies `LW = P` for a permutation matrix `P` (`P_ia = [i = σ a]`), so `WᵀUW = PᵀEP` is the Euler
matrix of `E` with relabelled vertices. -/
theorem prop_5_12 {W : Mat n} (hW : Outputs U w W) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i a, (L * W) i a = if i = σ a then 1 else 0) ∧
      Wᵀ * U * W = relabel σ E := by
  have hw := w_ne_zero hfr hψ hwψ
  -- the last step is a stop from step 2
  obtain ⟨st, hrst, rfl⟩ : ∃ st, Reach U w (.choose st) ∧ W = outW st := by
    rcases Relation.ReflTransGen.cases_tail hW with h | ⟨c, hc, ⟨e, hs⟩⟩
    · cases h
    · cases hs with
      | stop st _ => exact ⟨st, hc, rfl⟩
  have hval := valid_of_reach hU hfr hψ hwψ hrst rfl
  have hF := famOf_reach hw hrst rfl
  have hgram := (descent_inv hU hF).1
  have hob := (prop_5_4 hU hw hW).1
  set P := colMat (famOf st)
  have hWP : outW st = P := outW_eq st
  rw [hWP] at hob ⊢
  set R := L * P
  have hVR : Pᵀ * U * P = Rᵀ * E * R := by
    obtain ⟨-, hUL, -⟩ := hfr
    rw [hUL]; simp only [R, transpose_mul, Matrix.mul_assoc]
  have hVu : IsUnitri (Pᵀ * U * P) := by rw [← gram_eq_mul]; exact hgram
  have hdP : IsUnit P.det := basis_of_unitri hU hgram
  have hdR : IsUnit R.det := by rw [det_mul]; exact (hfr.det_unit hU).mul hdP
  have hR0 : ∀ i a, 0 ≤ R i a := by
    intro i a
    have h := (hval (st.slot a)).2 i
    have e : R i a = (L *ᵥ st.v (st.slot a)) i := by
      simp only [R, P, mul_apply, mulVec, dotProduct, colMat, famOf, Matrix.of_apply]
    rw [e]; exact h
  obtain ⟨σ, hσ⟩ := perm_of_nonneg hfr.1.1 hVu hob hVR hdR hR0
  refine ⟨σ, hσ, ?_⟩
  rw [hVR]
  ext a b
  simp only [relabel, Matrix.submatrix_apply, mul_apply, transpose_apply, hσ]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite]

end H

/-- **Theorem 5.11** (`thm:complete`, completeness). Under (H) (and `U` upper unitriangular),
Algorithm 5.2 does not fail; it outputs `W` with `WᵀUW` obtuse. -/
theorem thm_5_11 {U : Mat n} {w : Vec n} (hU : IsUnitri U) (hH : HypH U w) :
    ¬ Fails U w ∧ ∃ W, Outputs U w W ∧ IsObtuse (Wᵀ * U * W) := by
  obtain ⟨E, L, ψ, hfr, hψ, hwψ | hwψ⟩ := hH
  · exact complete_pos hU hfr hψ hwψ
  · have hw' : ∀ j, (((-w) j : ℤ) : ℝ) = ev ψ (col L j) := fun j => by
      simp only [Pi.neg_apply, Int.cast_neg, hwψ j, neg_neg]
    obtain ⟨hnf, W, hW, hob⟩ := complete_pos hU hfr hψ hw'
    obtain ⟨-, -, -, hF, hO, hT⟩ := neg_w (U := U) (w := w)
    refine ⟨fun h => hnf (hF.2 h), -W, (hO (-W)).1 (by rw [neg_neg]; exact hW), ?_⟩
    rw [hT]; exact hob

/-- Proposition 5.12 for `w = -ψL`: then `LW = -P`, and still `WᵀUW = PᵀEP`. -/
theorem prop_5_12_neg {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} (hU : IsUnitri U)
    (hfr : IsFrame U E L) (hψ : ∀ i, 0 < ψ i) (hwψ : ∀ j, (w j : ℝ) = -ev ψ (col L j)) {W : Mat n}
    (hW : Outputs U w W) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i a, (L * W) i a = -(if i = σ a then 1 else 0)) ∧
      Wᵀ * U * W = relabel σ E := by
  have hw' : ∀ j, (((-w) j : ℤ) : ℝ) = ev ψ (col L j) := fun j => by
    simp only [Pi.neg_apply, Int.cast_neg, hwψ j, neg_neg]
  obtain ⟨-, -, -, -, hO, hT⟩ := neg_w (U := U) (w := w)
  have hW' : Outputs U (-w) (-W) := (hO W).2 hW
  obtain ⟨σ, hσ, hV⟩ := prop_5_12 hU hfr hψ hw' hW'
  refine ⟨σ, fun i a => ?_, by rw [← hT]; exact hV⟩
  have := hσ i a
  rw [Matrix.mul_neg, Matrix.neg_apply] at this
  rw [← this, neg_neg]

end QuiverMutation.Paper
