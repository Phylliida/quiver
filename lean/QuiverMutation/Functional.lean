import QuiverMutation.Weyl
import QuiverMutation.Checker

/-!
# Functionals, positive systems and the Tits cone (writeup §2.4, Lemma `tits`)

A real functional `φ` on `ℤⁿ` is *generic* if it vanishes on no real root. Its positive system is
`P_φ = {β ∈ Δ : φ(β) > 0}` and its inversion set is `Inv(φ) = {β ∈ Δ⁺ : φ(β) < 0}`.

**Lemma `tits`.** If `φ` is generic and `Inv(φ)` is finite, there is `w ∈ W` with `P_φ = wΔ⁺` and
`φ(w e_i) > 0` for all `i`. Every element of `P_φ` is a nonnegative integer combination of the
simple system `Π_φ = {w e_1, …, w e_n}`, and `{β ∈ P_φ : φ(β) ≤ C}` is finite.

`P_φ` determines `Π_φ` (`simple_system_unique`). (The writeup says that `Π_φ` consists of the
indecomposable elements of `P_φ`. That is false for real roots, see erratum E1 in `PROGRESS.md`,
but uniqueness is all that is used.)
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Evaluation of a real functional on an integer vector. -/
def ev (φ : Fin n → ℝ) (v : Vec n) : ℝ := ∑ i, φ i * v i

/-- `φ ∘ M`. -/
def precomp (φ : Fin n → ℝ) (M : Mat n) : Fin n → ℝ := fun j => ev φ (M *ᵥ simple j)

lemma ev_add (φ : Fin n → ℝ) (v w : Vec n) : ev φ (v + w) = ev φ v + ev φ w := by
  simp [ev, mul_add, Finset.sum_add_distrib]

lemma ev_neg (φ : Fin n → ℝ) (v : Vec n) : ev φ (-v) = -ev φ v := by
  simp [ev, Finset.sum_neg_distrib]

lemma ev_smul (φ : Fin n → ℝ) (c : ℤ) (v : Vec n) : ev φ (c • v) = c * ev φ v := by
  simp [ev, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma ev_simple (φ : Fin n → ℝ) (i : Fin n) : ev φ (simple i) = φ i := by
  simp [ev, simple, Pi.single_apply]

lemma ev_eq_sum_simple (φ : Fin n → ℝ) (v : Vec n) : ev φ v = ∑ i, (v i : ℝ) * φ i := by
  simp [ev, mul_comm]

lemma ev_precomp (φ : Fin n → ℝ) (M : Mat n) (v : Vec n) : ev (precomp φ M) v = ev φ (M *ᵥ v) := by
  simp only [ev, precomp, simple, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section Tits

variable (B : Mat n)

/-- Positive real roots. -/
def PosRoot (v : Vec n) : Prop := IsRealRoot (cartan B) v ∧ Nonneg v

/-- `φ` vanishes on no real root. -/
def Generic (φ : Fin n → ℝ) : Prop := ∀ v, IsRealRoot (cartan B) v → ev φ v ≠ 0

/-- The positive system `P_φ`. -/
def PosSys (φ : Fin n → ℝ) : Set (Vec n) := {v | IsRealRoot (cartan B) v ∧ 0 < ev φ v}

/-- The inversion set `Inv(φ)`. -/
def InvSet (φ : Fin n → ℝ) : Set (Vec n) := {v | PosRoot B v ∧ ev φ v < 0}

/-- `w Δ⁺`. -/
def WPos (w : Mat n) : Set (Vec n) := {v | ∃ u, PosRoot B u ∧ v = w *ᵥ u}

variable {B}

lemma ev_pos_of_nonneg {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {v : Vec n} (hv : Nonneg v)
    (hne : v ≠ 0) : 0 < ev φ v := by
  rw [ev_eq_sum_simple]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hvi : 0 < (v i : ℝ) := by exact_mod_cast lt_of_le_of_ne (hv i) (Ne.symm hi)
  calc (0 : ℝ) < (v i : ℝ) * φ i := mul_pos hvi (hφ i)
    _ ≤ ∑ j, (v j : ℝ) * φ j := Finset.single_le_sum (f := fun j => (v j : ℝ) * φ j)
        (fun j _ => mul_nonneg (by exact_mod_cast hv j) (hφ j).le) (Finset.mem_univ i)

lemma realRoot_ne_zero (hB : IsSkew B) {v : Vec n} (hv : IsRealRoot (cartan B) v) : v ≠ 0 := by
  rintro rfl
  have := hv.bil_self (isCartanLike_cartan hB)
  simp [bil] at this

/-- Base case of Lemma `tits`. -/
lemma posSys_eq_of_invSet_empty (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
    (hinv : InvSet B φ = ∅) : (∀ i, 0 < φ i) ∧ PosSys B φ = WPos B 1 := by
  have hφ : ∀ i, 0 < φ i := by
    intro i
    have h1 := hgen _ (.simple i)
    rw [ev_simple] at h1
    rcases lt_or_gt_of_ne h1 with h | h
    · exfalso
      have : simple i ∈ InvSet B φ := ⟨⟨.simple i, fun j => by
        simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, by rw [ev_simple]; exact h⟩
      rw [hinv] at this; exact this
    · exact h
  refine ⟨hφ, Set.ext fun v => ⟨fun ⟨hr, hpos⟩ => ?_, fun ⟨u, ⟨hr, hu⟩, hv⟩ => ?_⟩⟩
  · refine ⟨v, ⟨hr, ?_⟩, by simp⟩
    rcases realRoot_nonneg_or_nonpos B hB hr with h | h
    · exact h
    · exfalso
      have : -v ∈ InvSet B φ := ⟨⟨hr.neg (isCartanLike_cartan hB), fun i => by
        simpa using h i⟩, by rw [ev_neg]; linarith⟩
      rw [hinv] at this; exact this
  · rw [one_mulVec] at hv; subst hv
    exact ⟨hr, ev_pos_of_nonneg hφ hu (realRoot_ne_zero hB hr)⟩

/-- `s_i` maps `Inv(φ) \ {e_i}` onto `Inv(φ ∘ s_i)`. -/
lemma invSet_precomp (hB : IsSkew B) {φ : Fin n → ℝ} {i : Fin n} (hi : ev φ (simple i) < 0) :
    InvSet B (precomp φ (reflMat (cartan B) (simple i))) =
      (reflMat (cartan B) (simple i) *ᵥ ·) '' (InvSet B φ \ {simple i}) := by
  have hS := isCartanLike_cartan hB
  set s := reflMat (cartan B) (simple i)
  have hss : ∀ v, s *ᵥ (s *ᵥ v) = v := reflSimple_reflSimple hS i
  ext v
  simp only [InvSet, PosRoot, Set.mem_setOf_eq, Set.mem_image, Set.mem_diff,
    Set.mem_singleton_iff, ev_precomp]
  constructor
  · rintro ⟨⟨hr, hnn⟩, hneg⟩
    refine ⟨s *ᵥ v, ⟨⟨⟨hr.reflect i, ?_⟩, hneg⟩, ?_⟩, hss v⟩
    · by_cases hv : v = simple i
      · exfalso; subst hv
        rw [show s *ᵥ simple i = -simple i by
          rw [reflMat_mulVec, bil_simple_simple hS]; ext; simp; ring, ev_neg] at hneg
        linarith
      · exact reflSimple_nonneg_of_ne hB hr hnn hv
    · intro h
      have := congrArg (s *ᵥ ·) h
      simp only [hss] at this
      rw [this, show s *ᵥ simple i = -simple i by
        rw [reflMat_mulVec, bil_simple_simple hS]; ext; simp; ring] at hnn
      have := hnn i; simp [simple] at this
  · rintro ⟨u, ⟨⟨⟨hr, hnn⟩, hneg⟩, hne⟩, rfl⟩
    refine ⟨⟨hr.reflect i, reflSimple_nonneg_of_ne hB hr hnn hne⟩, ?_⟩
    rw [hss]; exact hneg

lemma generic_precomp {φ : Fin n → ℝ} (hgen : Generic B φ) {M : Mat n} (hM : IsW (cartan B) M) :
    Generic B (precomp φ M) := by
  intro v hv; rw [ev_precomp]; exact hgen _ (hM.isRealRoot hv)

/-- **Writeup Lemma `tits`.** -/
theorem tits (hB : IsSkew B) :
    ∀ (k : ℕ) (φ : Fin n → ℝ), Generic B φ → (InvSet B φ).Finite → (InvSet B φ).ncard = k →
      ∃ w, IsW (cartan B) w ∧ (∀ i, 0 < ev φ (w *ᵥ simple i)) ∧ PosSys B φ = WPos B w
  | 0, φ, hgen, hfin, hk => by
    have hinv : InvSet B φ = ∅ := (Set.ncard_eq_zero hfin).1 hk
    obtain ⟨hφ, hP⟩ := posSys_eq_of_invSet_empty hB hgen hinv
    exact ⟨1, .one, fun i => by simpa [ev_simple] using hφ i, hP⟩
  | k + 1, φ, hgen, hfin, hk => by
    have hS := isCartanLike_cartan hB
    -- some simple root is inverted
    obtain ⟨i, hi⟩ : ∃ i, ev φ (simple i) < 0 := by
      by_contra hcon
      push Not at hcon
      have hφ : ∀ i, 0 < φ i := fun i => by
        have := hcon i; rw [ev_simple] at this
        exact lt_of_le_of_ne this (fun h => hgen _ (.simple i) (by rw [ev_simple]; exact h.symm))
      have : InvSet B φ = ∅ := Set.eq_empty_of_forall_notMem fun v ⟨⟨hr, hnn⟩, hneg⟩ =>
        absurd hneg (not_lt.2 (ev_pos_of_nonneg hφ hnn (realRoot_ne_zero hB hr)).le)
      rw [this, Set.ncard_empty] at hk; omega
    set s := reflMat (cartan B) (simple i)
    have hsW : IsW (cartan B) s := isW_simple i
    set φ' := precomp φ s
    have hmem : simple i ∈ InvSet B φ := ⟨⟨.simple i, fun j => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, hi⟩
    have hinv' := invSet_precomp hB hi
    have hinj : Function.Injective (s *ᵥ · : Vec n → Vec n) := fun a b h => by
      have := congrArg (s *ᵥ ·) h; simp only at this
      rwa [reflSimple_reflSimple hS, reflSimple_reflSimple hS] at this
    have hfin' : (InvSet B φ').Finite := by rw [hinv']; exact (hfin.diff).image _
    have hk' : (InvSet B φ').ncard = k := by
      rw [hinv', Set.ncard_image_of_injective _ hinj, Set.ncard_diff_singleton_of_mem hmem,
        hk]; rfl
    obtain ⟨w', hw', hpos', hP'⟩ := tits hB k φ' (generic_precomp hgen hsW) hfin' hk'
    refine ⟨s * w', hsW.comp hw', fun j => ?_, ?_⟩
    · have := hpos' j; rw [ev_precomp, mulVec_mulVec] at this; exact this
    · ext v
      have hss : ∀ v, s *ᵥ (s *ᵥ v) = v := reflSimple_reflSimple hS i
      constructor
      · rintro ⟨hr, hpos⟩
        have : s *ᵥ v ∈ PosSys B φ' := ⟨hr.reflect i, by rw [ev_precomp, hss]; exact hpos⟩
        rw [hP'] at this
        obtain ⟨u, hu, hv⟩ := this
        exact ⟨u, hu, by rw [← mulVec_mulVec, ← hv, hss]⟩
      · rintro ⟨u, hu, rfl⟩
        have : w' *ᵥ u ∈ PosSys B φ' := by rw [hP']; exact ⟨u, hu, rfl⟩
        obtain ⟨hr, hpos⟩ := this
        rw [ev_precomp] at hpos
        exact ⟨by rw [← mulVec_mulVec]; exact hr.reflect i, by rwa [← mulVec_mulVec]⟩


/-- Elements of `wΔ⁺` are nonnegative integer combinations of the `w e_i`. -/
lemma mulVec_eq_sum_simple (w : Mat n) (u : Vec n) : w *ᵥ u = ∑ i, u i • (w *ᵥ simple i) := by
  ext k
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma ev_sum_smul (φ : Fin n → ℝ) (c : Fin n → ℤ) (v : Fin n → Vec n) :
    ev φ (∑ i, c i • v i) = ∑ i, (c i : ℝ) * ev φ (v i) := by
  simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Lemma `tits`: `{β ∈ P_φ : φ(β) ≤ C}` is finite. -/
lemma finite_posSys_le {φ : Fin n → ℝ} {w : Mat n} (hw : ∀ i, 0 < ev φ (w *ᵥ simple i))
    (hP : PosSys B φ = WPos B w) (C : ℝ) : {v | v ∈ PosSys B φ ∧ ev φ v ≤ C}.Finite := by
  -- `δ = min_i φ(w e_i) > 0`
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ev φ (w *ᵥ simple i) := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ
        (fun i => ev φ (w *ᵥ simple i)) Finset.univ_nonempty
      exact ⟨_, hw i0, fun i => hi0 i (Finset.mem_univ _)⟩
  set K : ℕ := ⌈C / δ⌉₊
  have hbox : {v | v ∈ PosSys B φ ∧ ev φ v ≤ C} ⊆
      (w *ᵥ ·) '' (↑(Fintype.piFinset fun _ : Fin n => Finset.Icc (0 : ℤ) K) : Set (Vec n)) := by
    rintro v ⟨hv, hC⟩
    rw [hP] at hv
    obtain ⟨u, ⟨hr, hu⟩, rfl⟩ := hv
    refine ⟨u, ?_, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    refine ⟨hu i, ?_⟩
    have hsum : ev φ (w *ᵥ u) = ∑ j, (u j : ℝ) * ev φ (w *ᵥ simple j) := by
      rw [mulVec_eq_sum_simple, ev_sum_smul]
    have hle : (u i : ℝ) * δ ≤ C := by
      calc (u i : ℝ) * δ ≤ (u i : ℝ) * ev φ (w *ᵥ simple i) :=
            mul_le_mul_of_nonneg_left (hδle i) (by exact_mod_cast hu i)
        _ ≤ ∑ j, (u j : ℝ) * ev φ (w *ᵥ simple j) :=
            Finset.single_le_sum (f := fun j => (u j : ℝ) * ev φ (w *ᵥ simple j))
              (fun j _ => mul_nonneg (by exact_mod_cast hu j) (hw j).le) (Finset.mem_univ i)
        _ ≤ C := hsum ▸ hC
    have : (u i : ℝ) ≤ C / δ := by rw [le_div_iff₀ hδ]; exact hle
    have h2 : (u i : ℝ) ≤ (K : ℝ) := this.trans (Nat.le_ceil _)
    exact_mod_cast h2
  exact (Set.Finite.image _ (Finset.finite_toSet _)).subset hbox

/-- Height `Σ v_i` is positive on nonzero nonnegative vectors, and `1` only on simple vectors. -/
lemma eq_simple_of_height_eq_one {v : Vec n} (hv : Nonneg v) (h : height v = 1) :
    ∃ j, v = simple j := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon; push Not at hcon; simp [height, hcon] at h
  refine ⟨j, funext fun k => ?_⟩
  have hsum : ∑ k, v k = 1 := h
  have hvj : 1 ≤ v j := by have := hv j; omega
  have hrest : ∑ k ∈ Finset.univ.erase j, v k = 1 - v j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hsum; linarith
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase j, v k := Finset.sum_nonneg fun k _ => hv k
  by_cases hk : k = j
  · subst hk; simp [simple]; omega
  · have : v k ≤ ∑ k ∈ Finset.univ.erase j, v k :=
      Finset.single_le_sum (fun k _ => hv k) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    simp [simple, hk]; have := hv k; omega

lemma one_le_height {v : Vec n} (hv : Nonneg v) (hne : v ≠ 0) : 1 ≤ height v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hne (funext hcon)
  have : v j ≤ height v := Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ j)
  have := hv j; omega

lemma height_sum_smul (c : Fin n → ℤ) (v : Fin n → Vec n) :
    height (∑ i, c i • v i) = ∑ i, c i * height (v i) := by
  simp only [height, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- A positive system determines its simple system: if `wΔ⁺ = w'Δ⁺`, then every `w e_i` is some
`w' e_j`. -/
theorem simple_system_unique (hB : IsSkew B) {w w' : Mat n} (hw : IsW (cartan B) w)
    (hw' : IsW (cartan B) w') (h : WPos B w = WPos B w') (i : Fin n) :
    ∃ j, w *ᵥ simple i = w' *ᵥ simple j := by
  have hS := isCartanLike_cartan hB
  obtain ⟨N, hN, hNw', hw'N⟩ := hw'.exists_inv hS
  obtain ⟨M, hM, hMw, hwM⟩ := hw.exists_inv hS
  -- `u = N w` and `u⁻¹ = M w'` preserve `Δ⁺`
  have hfwd : ∀ x, PosRoot B x → PosRoot B ((N * w) *ᵥ x) := by
    intro x hx
    have : w *ᵥ x ∈ WPos B w' := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := this
    rwa [← mulVec_mulVec, hxy, mulVec_mulVec, hNw', one_mulVec]
  have hbwd : ∀ x, PosRoot B x → PosRoot B ((M * w') *ᵥ x) := by
    intro x hx
    have : w' *ᵥ x ∈ WPos B w := h.symm ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := this
    rwa [← mulVec_mulVec, hxy, mulVec_mulVec, hMw, one_mulVec]
  set x := (N * w) *ᵥ simple i
  have hx : PosRoot B x := hfwd _ ⟨.simple i, fun j => by
    simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩
  -- `e_i = Σ_j x_j (M w') e_j`
  have hback : (M * w') *ᵥ x = simple i := by
    simp only [x, mulVec_mulVec]
    rw [show M * w' * (N * w) = M * (w' * N) * w by simp only [Matrix.mul_assoc], hw'N,
      Matrix.mul_one, hMw, one_mulVec]
  have hht : height (simple i : Vec n) = ∑ j, x j * height ((M * w') *ᵥ simple j) := by
    rw [← hback, mulVec_eq_sum_simple, height_sum_smul]
  have hge : ∑ j, x j * height ((M * w') *ᵥ simple j) ≥ height x := by
    unfold height
    refine Finset.sum_le_sum fun j _ => ?_
    have hpj := hbwd (simple j) ⟨.simple j, fun k => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩
    have h1 := one_le_height hpj.2 (realRoot_ne_zero hB hpj.1)
    unfold height at h1
    nlinarith [hx.2 j]
  have hsi : height (simple i : Vec n) = 1 := by simp [height, simple]
  have hx1 : height x = 1 := le_antisymm (by linarith) (one_le_height hx.2 (realRoot_ne_zero hB hx.1))
  obtain ⟨j, hj⟩ := eq_simple_of_height_eq_one hx.2 hx1
  refine ⟨j, ?_⟩
  rw [← hj]
  simp only [x, mulVec_mulVec, ← Matrix.mul_assoc, hw'N, Matrix.one_mul]

end Tits

end QuiverMutation
