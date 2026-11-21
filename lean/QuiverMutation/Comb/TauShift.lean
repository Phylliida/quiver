import QuiverMutation.Comb.Reroot
import QuiverMutation.ProjRoots

/-!
# Class-level dynamics, the trichotomy, and Lemma `tau-shift` (axiom-removal milestone M-A4)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.3 (F3). Notation as in `Reroot.lean`: `Φ = coxeter
B⁰`, `[P_i] = projClass B⁰ i`, `[I_i] = injClass B⁰ i`, `d_a(ks) = dvec B⁰ ks a`,
`tclass B⁰ m i = Φ^m [P_i]` (the class of `τ^m P_i`).

The only input from wildness is `TclassSep B⁰`: no transjective class is minus another one. For
connected wild `B⁰` it holds because the Perron functional `p` is positive on all of them
(`pF_tclass_pos`); it is discharged in `TauShift.lean`, outside `Comb/`. From it and the inversion
sets of `Φ^{±1}` (`Weyl.lean`):
* `tclass_nonneg_of_sep`, `tclass_nonpos_of_sep`: `Φ^m [P_i] ≥ 0` for `m ≤ 0`, `≤ 0` for `m ≥ 1`;
  `tclass_inj_of_sep`. (These replace `TF.tclass_nonneg'`, `TF.tclass_nonpos'`, `tclass_inj`,
  whose import closure contains the object layer.)
* `tcls y` is minus the class of the transjective lift `cT y`: `-[τ^{y₁} P_{y₂}]` for `y₁ ≤ 0`,
  `[τ^{y₁-1} P_{y₂}]` for `y₁ ≥ 1` (so `tcls (1, i) = [P_i]`, `tcls (0, i) = -[P_i]`).
* **The trichotomy** `dvec_tcls_or_regClass`: every `d`-vector is `tcls y` for a unique `y`
  (`tcls_injective`), or regular (`IsRegClass`: minus a positive real root that is not `±` a
  transjective class), and not both (`tcls_not_regClass`). Replaces `fd_cases`, `cT_injective`,
  `cT_ne_regular`.
* **Dynamics**: `tauInvD (tcls y) = tcls (y₁ - 1, y₂)`, `tauD (tcls y) = tcls (y₁ + 1, y₂)`
  (`tauInvD_tcls`, `tauD_tcls`, iterates); on regular classes `tauInvD = Φ⁻¹`, `tauD = Φ`, and
  regular `d`-vectors stay regular under re-rooting (`regClass_revRep`, `regClass_srcRep`).
  Replaces `tauC_cT`, `tauC_iter_cT`, `tauC_iter_regular`.
* **Stabilization** `stable_dvec'`: `Φ^m d((srcRep' m).reverse ++ ks)` is eventually constant;
  `stable_C'` for the `C`-matrices (linear algebra `stable_C_of_dvec'`, a copy of
  `SelectExists.stable_C_of_dvec`). Mirror for the `λ₊` side: `stable_dvec_plus'`, `stable_C_plus'`
  (`Φ^{-m}` at `srcRep' m ++ ks`).
* **Lemma `tau-shift`** `tauShift_of_tclassSep`, with the statement of `tauShift`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Powers of `Φ` (copies of `ClusterCat` lemmas) -/

lemma coxPow_mul_coxPow' (B0 : Mat n) (a b : ℤ) :
    coxPow (companion_isUnitri B0) a * coxPow (companion_isUnitri B0) b =
      coxPow (companion_isUnitri B0) (a + b) := by
  unfold coxPow; rw [← Units.val_mul, ← _root_.zpow_add]

lemma coxPow_mulVec_tclass' (B0 : Mat n) (a b : ℤ) (i : Fin n) :
    coxPow (companion_isUnitri B0) a *ᵥ tclass B0 b i = tclass B0 (a + b) i := by
  unfold tclass; rw [mulVec_mulVec, coxPow_mul_coxPow']

lemma coxPow_natCast_eq' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (m : ℕ) :
    coxPow (companion_isUnitri B0) (m : ℤ) = coxeter B0 ^ m := by
  have hcox : coxeter B0 = (coxUnit (companion_isUnitri B0)).val := by
    simp [coxUnit, coxeter, cartan_eq_companion_add hskew hup]
  unfold coxPow; rw [zpow_natCast, Units.val_pow_eq_pow_val, ← hcox]

lemma coxPow_zero' (B0 : Mat n) : coxPow (companion_isUnitri B0) 0 = 1 := by
  simp [coxPow]

lemma tclass_zero_eq (B0 : Mat n) (i : Fin n) : tclass B0 0 i = projClass B0 i := by
  rw [tclass, coxPow_zero', one_mulVec]

lemma coxPow_mulVec_coxPow_neg (B0 : Mat n) (m : ℤ) (v : Vec n) :
    coxPow (companion_isUnitri B0) m *ᵥ (coxPow (companion_isUnitri B0) (-m) *ᵥ v) = v := by
  rw [mulVec_mulVec, (coxPow_inv (companion_isUnitri B0) m).2, one_mulVec]

lemma tclass_ne_zero (B0 : Mat n) (m : ℤ) (i : Fin n) : tclass B0 m i ≠ 0 := by
  intro h
  have h1 := coxPow_mulVec_tclass' B0 (-m) m i
  rw [h, mulVec_zero, neg_add_cancel, tclass_zero_eq] at h1
  have := congrFun h1 i
  rw [projClass_self] at this
  simp at this

/-- A vector that is both `≥ 0` and `≤ 0` vanishes. -/
lemma vec_eq_zero_of_nonneg_nonpos {v : Vec n} (h1 : Nonneg v) (h2 : Nonpos v) : v = 0 := by
  funext i; exact le_antisymm (h2 i) (h1 i)

lemma nonpos_neg_iff_nonneg {v : Vec n} : Nonpos (-v) ↔ Nonneg v := by
  simp only [Nonpos, Nonneg, Pi.neg_apply, neg_nonpos]

lemma nonneg_neg_iff_nonpos {v : Vec n} : Nonneg (-v) ↔ Nonpos v := by
  simp only [Nonpos, Nonneg, Pi.neg_apply, neg_nonneg]

/-! ### Transjective classes under `TclassSep` -/

/-- **No transjective class is minus another one**: `[τ^a P_i] ≠ -[τ^b P_j]`. For connected wild
`B⁰` this holds since the Perron functional `p` is positive on all transjective classes
(`pF_tclass_pos`; discharged as `tclassSep` in `TauShift.lean`). It is the only input from
wildness in this file. -/
def TclassSep (B0 : Mat n) : Prop := ∀ (a b : ℤ) (i j : Fin n), tclass B0 a i ≠ -tclass B0 b j

section Tclass

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hT : TclassSep B0)
include hskew hup hT

/-- Preprojective classes are positive: `Φ^m [P_i] ≥ 0` for `m ≤ 0`. A first negative step
`Φ⁻¹ β ≤ 0` would force `β = [I_l]` (inversion set of `Φ⁻¹`), and then `Φ⁻¹ β = -[P_l]`. -/
theorem tclass_nonneg_of_sep {m : ℤ} (hm : m ≤ 0) (i : Fin n) : Nonneg (tclass B0 m i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
  induction k with
  | zero => rw [Nat.cast_zero, neg_zero, tclass_zero_eq]; exact projClass_nonneg hup i
  | succ k ih =>
    have h := ih (by omega)
    have hstep : tclass B0 (-((k + 1 : ℕ) : ℤ)) i =
        coxPow (companion_isUnitri B0) (-1) *ᵥ tclass B0 (-(k : ℤ)) i := by
      rw [coxPow_mulVec_tclass']; congr 1; push_cast; ring
    rw [hstep]
    rcases coxeter_inv_nonneg_or_eq_injClass hskew hup (tclass_isRealRoot hskew hup _ i) h with
      h' | ⟨l, hl⟩
    · exact h'
    · exfalso
      have e := coxPow_neg_one_mulVec_injClass hskew hup l
      rw [← hl, coxPow_mulVec_tclass', ← tclass_zero_eq] at e
      exact hT _ _ _ _ e

/-- Preinjective classes are negative: `Φ^m [P_i] ≤ 0` for `m ≥ 1`. -/
theorem tclass_nonpos_of_sep {m : ℤ} (hm : 1 ≤ m) (i : Fin n) : Nonpos (tclass B0 m i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, tclass, ← coxeter_eq_coxPow_one hskew hup,
      coxeter_mulVec_projClass hskew hup, nonpos_neg_iff_nonneg]
    exact injClass_nonneg hup i
  | succ k ih =>
    have h := nonneg_neg_iff_nonpos.2 (ih (by omega))
    have hr : IsRealRoot (cartan B0) (-tclass B0 ((k : ℤ) + 1) i) :=
      (tclass_isRealRoot hskew hup _ i).neg (isCartanLike_cartan hskew)
    have hstep : tclass B0 (((k + 1 : ℕ) : ℤ) + 1) i =
        -(coxeter B0 *ᵥ -tclass B0 ((k : ℤ) + 1) i) := by
      rw [mulVec_neg, neg_neg, coxeter_eq_coxPow_one hskew hup, coxPow_mulVec_tclass']
      congr 1; push_cast; ring
    rw [hstep, nonpos_neg_iff_nonneg]
    rcases coxeter_nonneg_or_eq_projClass hskew hup hr h with h' | ⟨l, hl⟩
    · exact h'
    · exfalso
      rw [← tclass_zero_eq, neg_eq_iff_eq_neg] at hl
      exact hT _ _ _ _ hl

/-- Distinct vertices of the transjective component have distinct classes. -/
theorem tclass_inj_of_sep {a b : ℤ} {i j : Fin n} (h : tclass B0 a i = tclass B0 b j) :
    a = b ∧ i = j := by
  -- `[P_i] = Φ^{b-a} [P_j]` is impossible for `b - a ≥ 1` (signs at `i`)
  have key : ∀ (a b : ℤ) (i j : Fin n), a < b → tclass B0 a i ≠ tclass B0 b j := by
    intro a b i j hab e
    have e' := congrArg (fun v => coxPow (companion_isUnitri B0) (-a) *ᵥ v) e
    simp only [coxPow_mulVec_tclass', neg_add_cancel, tclass_zero_eq] at e'
    have h1 := tclass_nonpos_of_sep hskew hup hT (m := -a + b) (by omega) j i
    rw [← e', projClass_self] at h1
    omega
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (key a b i j hab)
  · refine ⟨rfl, ?_⟩
    have e' := congrArg (fun v => coxPow (companion_isUnitri B0) (-a) *ᵥ v) h
    simp only [coxPow_mulVec_tclass', neg_add_cancel, tclass_zero_eq] at e'
    exact projClass_injective B0 e'
  · exact absurd h.symm (key b a j i hab)

end Tclass

/-! ### The classes `tcls` and the trichotomy -/

/-- Minus the class of the transjective lift `cT y`: `-[τ^{y₁} P_{y₂}]` for `y₁ ≤ 0`, and
`[τ^{y₁-1} P_{y₂}]` (the class of `-(τ^{y₁-1} P_{y₂})[1]`) for `y₁ ≥ 1`. -/
def tcls (B0 : Mat n) (y : ℤ × Fin n) : Vec n :=
  if y.1 ≤ 0 then -tclass B0 y.1 y.2 else tclass B0 (y.1 - 1) y.2

lemma tcls_of_nonpos (B0 : Mat n) {y : ℤ × Fin n} (h : y.1 ≤ 0) :
    tcls B0 y = -tclass B0 y.1 y.2 := if_pos h

lemma tcls_of_pos (B0 : Mat n) {y : ℤ × Fin n} (h : 1 ≤ y.1) :
    tcls B0 y = tclass B0 (y.1 - 1) y.2 := if_neg (by omega)

lemma tcls_one (B0 : Mat n) (i : Fin n) : tcls B0 (1, i) = projClass B0 i := by
  rw [tcls_of_pos B0 (le_refl _), sub_self, tclass_zero_eq]

lemma tcls_zero (B0 : Mat n) (i : Fin n) : tcls B0 (0, i) = -projClass B0 i := by
  rw [tcls_of_nonpos B0 (le_refl _), tclass_zero_eq]

/-- `tcls y` is `±` a transjective class. -/
lemma tcls_cases (B0 : Mat n) (y : ℤ × Fin n) :
    ∃ (a : ℤ) (i : Fin n), tcls B0 y = tclass B0 a i ∨ tcls B0 y = -tclass B0 a i := by
  by_cases h : y.1 ≤ 0
  · exact ⟨y.1, y.2, Or.inr (tcls_of_nonpos B0 h)⟩
  · exact ⟨y.1 - 1, y.2, Or.inl (tcls_of_pos B0 (by omega))⟩

/-- A **regular class** (minus the class of a regular module): `v ≤ 0` is a real root, and `v` is
not `±` a transjective class. -/
def IsRegClass (B0 : Mat n) (v : Vec n) : Prop :=
  Nonpos v ∧ IsRealRoot (cartan B0) v ∧
    ∀ (a : ℤ) (i : Fin n), v ≠ tclass B0 a i ∧ v ≠ -tclass B0 a i

lemma tcls_not_regClass (B0 : Mat n) (y : ℤ × Fin n) : ¬ IsRegClass B0 (tcls B0 y) := by
  rintro ⟨-, -, h⟩
  obtain ⟨a, i, e | e⟩ := tcls_cases B0 y
  · exact (h a i).1 e
  · exact (h a i).2 e

lemma IsRegClass.ne_projClass {B0 : Mat n} {v : Vec n} (h : IsRegClass B0 v) (i : Fin n) :
    v ≠ projClass B0 i := by
  rw [← tclass_zero_eq]; exact (h.2.2 0 i).1

lemma IsRegClass.ne_neg_projClass {B0 : Mat n} {v : Vec n} (h : IsRegClass B0 v) (i : Fin n) :
    v ≠ -projClass B0 i := by
  rw [← tclass_zero_eq]; exact (h.2.2 0 i).2

section Trichotomy

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hT : TclassSep B0)
include hskew hup hT

/-- `tcls` is injective. -/
theorem tcls_injective : Function.Injective (tcls B0) := by
  intro x y h
  by_cases hx : x.1 ≤ 0 <;> by_cases hy : y.1 ≤ 0
  · rw [tcls_of_nonpos B0 hx, tcls_of_nonpos B0 hy, neg_inj] at h
    obtain ⟨h1, h2⟩ := tclass_inj_of_sep hskew hup hT h
    exact Prod.ext h1 h2
  · rw [tcls_of_nonpos B0 hx, tcls_of_pos B0 (by omega)] at h
    exact absurd h.symm (hT _ _ _ _)
  · rw [tcls_of_pos B0 (by omega), tcls_of_nonpos B0 hy] at h
    exact absurd h (hT _ _ _ _)
  · rw [tcls_of_pos B0 (by omega), tcls_of_pos B0 (by omega)] at h
    obtain ⟨h1, h2⟩ := tclass_inj_of_sep hskew hup hT h
    exact Prod.ext (by omega) h2

/-- **The trichotomy for sign-shaped real roots**: a real root `v` with `v ≤ 0` or `v = [P_i]` is
`tcls y` for some `y`, or regular. -/
theorem tcls_or_regClass {v : Vec n} (hv : IsRealRoot (cartan B0) v)
    (hs : Nonpos v ∨ ∃ i, v = projClass B0 i) : (∃ y, v = tcls B0 y) ∨ IsRegClass B0 v := by
  rcases hs with hn | ⟨i, rfl⟩
  · by_cases h : ∃ (a : ℤ) (i : Fin n), v = tclass B0 a i ∨ v = -tclass B0 a i
    · left
      obtain ⟨a, i, e | e⟩ := h
      · by_cases ha : a ≤ 0
        · exfalso
          have := vec_eq_zero_of_nonneg_nonpos (e ▸ tclass_nonneg_of_sep hskew hup hT ha i) hn
          exact tclass_ne_zero B0 a i (e ▸ this)
        · exact ⟨(a + 1, i), by rw [tcls_of_pos B0 (by simp; omega), e]; simp⟩
      · by_cases ha : a ≤ 0
        · exact ⟨(a, i), by rw [tcls_of_nonpos B0 ha, e]⟩
        · exfalso
          have := vec_eq_zero_of_nonneg_nonpos
            (e ▸ nonneg_neg_iff_nonpos.2 (tclass_nonpos_of_sep hskew hup hT (by omega) i)) hn
          rw [e, neg_eq_zero] at this
          exact tclass_ne_zero B0 a i this
    · right
      push Not at h
      exact ⟨hn, hv, h⟩
  · exact Or.inl ⟨(1, i), (tcls_one B0 i).symm⟩

/-- **The trichotomy** (blueprint §3.3): every `d`-vector is transjective, `d_a = tcls y` (for a
unique `y`, `tcls_injective`), or regular (and not both, `tcls_not_regClass`). -/
theorem dvec_tcls_or_regClass (ks : List (Fin n)) (a : Fin n) :
    (∃ y, dvec B0 ks a = tcls B0 y) ∨ IsRegClass B0 (dvec B0 ks a) :=
  tcls_or_regClass hskew hup hT (dvec_isRealRoot hskew hup ks a) (dvec_sign hskew hup ks a)

/-! ### Dynamics -/

/-- `τ_C⁻¹` on transjective classes: `tauInvD (tcls y) = tcls (y₁ - 1, y₂)`. -/
theorem tauInvD_tcls (y : ℤ × Fin n) : tauInvD B0 (tcls B0 y) = tcls B0 (y.1 - 1, y.2) := by
  obtain ⟨a, i⟩ := y
  simp only
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · rw [tcls_of_nonpos B0 (show a ≤ 0 by omega), tcls_of_nonpos B0 (show a - 1 ≤ 0 by simp; omega),
      tauInvD_of_not fun j e => hT 0 a j i (by rw [tclass_zero_eq]; exact e.symm), mulVec_neg,
      coxPow_mulVec_tclass']
    simp only; congr 2; ring
  · rw [tcls_one, tauInvD_projClass, sub_self, tcls_zero]
  · rw [tcls_of_pos B0 (show 1 ≤ a by omega), tcls_of_pos B0 (show 1 ≤ a - 1 by simp; omega),
      tauInvD_of_not fun j e => by
        rw [← tclass_zero_eq] at e
        have := (tclass_inj_of_sep hskew hup hT e).1
        omega,
      coxPow_mulVec_tclass']
    simp only; congr 1; ring

/-- `τ_C` on transjective classes: `tauD (tcls y) = tcls (y₁ + 1, y₂)`. -/
theorem tauD_tcls (y : ℤ × Fin n) : tauD B0 (tcls B0 y) = tcls B0 (y.1 + 1, y.2) := by
  obtain ⟨a, i⟩ := y
  simp only
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [tcls_of_nonpos B0 (show a ≤ 0 by omega), tcls_of_nonpos B0 (show a + 1 ≤ 0 by simp; omega),
      tauD_of_not fun j e => by
        rw [neg_inj, ← tclass_zero_eq] at e
        have := (tclass_inj_of_sep hskew hup hT e).1
        omega,
      mulVec_neg, coxeter_eq_coxPow_one hskew hup, coxPow_mulVec_tclass']
    simp only; congr 2; ring
  · rw [tcls_zero, tauD_neg_projClass, zero_add, tcls_one]
  · rw [tcls_of_pos B0 (show 1 ≤ a by omega), tcls_of_pos B0 (show 1 ≤ a + 1 by simp; omega),
      tauD_of_not fun j e => hT (a - 1) 0 i j (by rw [tclass_zero_eq]; exact e),
      coxeter_eq_coxPow_one hskew hup, coxPow_mulVec_tclass']
    simp only; congr 1; ring

theorem iterate_tauInvD_tcls (m : ℕ) (y : ℤ × Fin n) :
    (tauInvD B0)^[m] (tcls B0 y) = tcls B0 (y.1 - m, y.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, tauInvD_tcls hskew hup hT]
    simp only; congr 2; push_cast; ring

theorem iterate_tauD_tcls (m : ℕ) (y : ℤ × Fin n) :
    (tauD B0)^[m] (tcls B0 y) = tcls B0 (y.1 + m, y.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, tauD_tcls hskew hup hT]
    simp only; congr 2; push_cast; ring

omit hskew hup hT in
/-- On regular classes `tauInvD = Φ⁻¹`. -/
theorem tauInvD_regClass {v : Vec n} (hv : IsRegClass B0 v) :
    tauInvD B0 v = coxPow (companion_isUnitri B0) (-1) *ᵥ v :=
  tauInvD_of_not hv.ne_projClass

omit hskew hup hT in
/-- On regular classes `tauD = Φ`. -/
theorem tauD_regClass {v : Vec n} (hv : IsRegClass B0 v) : tauD B0 v = coxeter B0 *ᵥ v :=
  tauD_of_not hv.ne_neg_projClass

/-- A regular `d`-vector stays regular under the reversed source round (`d ↦ Φ⁻¹ d`): otherwise
the new `d`-vector is some `tcls y`, and `d = tauD (tcls y) = tcls (y₁ + 1, y₂)`. -/
theorem regClass_revRound {ks : List (Fin n)} {a : Fin n} (h : IsRegClass B0 (dvec B0 ks a)) :
    IsRegClass B0 (dvec B0 ((srcRound n).reverse ++ ks) a) ∧
      dvec B0 ((srcRound n).reverse ++ ks) a =
        coxPow (companion_isUnitri B0) (-1) *ᵥ dvec B0 ks a := by
  have e := dvec_revRound_append hskew hup ks a
  rw [tauInvD_regClass h] at e
  refine ⟨?_, e⟩
  rcases dvec_tcls_or_regClass hskew hup hT ((srcRound n).reverse ++ ks) a with ⟨y, hy⟩ | hr
  · exfalso
    have h1 := tauD_tauInvD_dvec hskew hup ks a
    rw [← dvec_revRound_append hskew hup, hy, tauD_tcls hskew hup hT] at h1
    exact tcls_not_regClass B0 _ (h1 ▸ h)
  · exact hr

/-- A regular `d`-vector stays regular under the source round (`d ↦ Φ d`). -/
theorem regClass_srcRound {ks : List (Fin n)} {a : Fin n} (h : IsRegClass B0 (dvec B0 ks a)) :
    IsRegClass B0 (dvec B0 (srcRound n ++ ks) a) ∧
      dvec B0 (srcRound n ++ ks) a = coxeter B0 *ᵥ dvec B0 ks a := by
  have e := dvec_srcRound_append hskew hup ks a
  rw [tauD_regClass h] at e
  refine ⟨?_, e⟩
  rcases dvec_tcls_or_regClass hskew hup hT (srcRound n ++ ks) a with ⟨y, hy⟩ | hr
  · exfalso
    have h1 := tauInvD_tauD_dvec hskew hup ks a
    rw [← dvec_srcRound_append hskew hup, hy, tauInvD_tcls hskew hup hT] at h1
    exact tcls_not_regClass B0 _ (h1 ▸ h)
  · exact hr

/-- Iterated: along `(srcRep' m).reverse` a regular `d`-vector `d` becomes `Φ^{-m} d`, regular. -/
theorem regClass_revRep {ks : List (Fin n)} {a : Fin n} (h : IsRegClass B0 (dvec B0 ks a))
    (m : ℕ) : IsRegClass B0 (dvec B0 ((srcRep' n m).reverse ++ ks) a) ∧
      dvec B0 ((srcRep' n m).reverse ++ ks) a =
        coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ dvec B0 ks a := by
  induction m with
  | zero => simpa [srcRep', coxPow_zero'] using h
  | succ m ih =>
    have hl : (srcRep' n (m + 1)).reverse ++ ks =
        (srcRound n).reverse ++ ((srcRep' n m).reverse ++ ks) := by
      rw [srcRep'_succ', List.reverse_append, List.append_assoc]
    obtain ⟨h1, e1⟩ := regClass_revRound hskew hup hT ih.1
    rw [hl]
    refine ⟨h1, ?_⟩
    rw [e1, ih.2, mulVec_mulVec, coxPow_mul_coxPow']
    congr 2; push_cast; ring

/-- Iterated: along `srcRep' m` a regular `d`-vector `d` becomes `Φ^m d`, regular. -/
theorem regClass_srcRep {ks : List (Fin n)} {a : Fin n} (h : IsRegClass B0 (dvec B0 ks a))
    (m : ℕ) : IsRegClass B0 (dvec B0 (srcRep' n m ++ ks) a) ∧
      dvec B0 (srcRep' n m ++ ks) a = coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ks a := by
  induction m with
  | zero => simpa [srcRep', coxPow_zero'] using h
  | succ m ih =>
    have hl : srcRep' n (m + 1) ++ ks = srcRound n ++ (srcRep' n m ++ ks) := by
      rw [srcRep'_succ, List.append_assoc]
    obtain ⟨h1, e1⟩ := regClass_srcRound hskew hup hT ih.1
    rw [hl]
    refine ⟨h1, ?_⟩
    rw [e1, ih.2, coxeter_eq_coxPow_one hskew hup, mulVec_mulVec, coxPow_mul_coxPow']
    congr 2; push_cast; ring

/-! ### Stabilization -/

/-- **Stabilization** (blueprint §3.3): `Φ^m d((srcRep' m).reverse ++ ks)` does not depend on
`m ≥ M`. A transjective `d = tcls y` moves to `tcls (y₁ - m, y₂) = -Φ^{y₁-m}[P_{y₂}]` once
`m ≥ y₁`; a regular `d` moves to `Φ^{-m} d`. -/
theorem stable_dvec' (ks : List (Fin n)) : ∃ (M : ℕ) (w : Fin n → Vec n), ∀ m, M ≤ m → ∀ i,
    coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ((srcRep' n m).reverse ++ ks) i = w i := by
  have hcase : ∀ i, ∃ (b : ℕ) (v : Vec n), ∀ m, b ≤ m →
      coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ((srcRep' n m).reverse ++ ks) i = v := by
    intro i
    rcases dvec_tcls_or_regClass hskew hup hT ks i with ⟨y, hy⟩ | hreg
    · refine ⟨y.1.toNat, -tclass B0 y.1 y.2, fun m hm => ?_⟩
      rw [dvec_revRep_append hskew hup, hy, iterate_tauInvD_tcls hskew hup hT,
        tcls_of_nonpos B0 (show y.1 - (m : ℤ) ≤ 0 by omega), mulVec_neg,
        coxPow_mulVec_tclass']
      simp only; congr 2; ring
    · exact ⟨0, dvec B0 ks i, fun m _ => by
        rw [(regClass_revRep hskew hup hT hreg m).2, coxPow_mulVec_coxPow_neg]⟩
  choose b v hbv using hcase
  exact ⟨Finset.univ.sup b, v,
    fun m hm i => hbv i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm)⟩

/-- Mirror for the `λ₊` side: `Φ^{-m} d(srcRep' m ++ ks)` does not depend on `m ≥ M`. -/
theorem stable_dvec_plus' (ks : List (Fin n)) : ∃ (M : ℕ) (w : Fin n → Vec n), ∀ m, M ≤ m → ∀ i,
    coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ dvec B0 (srcRep' n m ++ ks) i = w i := by
  have hcase : ∀ i, ∃ (b : ℕ) (v : Vec n), ∀ m, b ≤ m →
      coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ dvec B0 (srcRep' n m ++ ks) i = v := by
    intro i
    rcases dvec_tcls_or_regClass hskew hup hT ks i with ⟨y, hy⟩ | hreg
    · refine ⟨(1 - y.1).toNat, tclass B0 (y.1 - 1) y.2, fun m hm => ?_⟩
      rw [dvec_srcRep_append hskew hup, hy, iterate_tauD_tcls hskew hup hT,
        tcls_of_pos B0 (show 1 ≤ y.1 + (m : ℤ) by omega), coxPow_mulVec_tclass']
      simp only; congr 1; ring
    · exact ⟨0, dvec B0 ks i, fun m _ => by
        rw [(regClass_srcRep hskew hup hT hreg m).2, ← neg_neg ((m : ℤ)), neg_neg (-(m : ℤ)),
          coxPow_mulVec_coxPow_neg]⟩
  choose b v hbv using hcase
  exact ⟨Finset.univ.sup b, v,
    fun m hm i => hbv i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm)⟩

end Trichotomy

/-- If `Φ^{e m} d` is eventually constant along a family of seeds, so is `Φ^{e m} C` (copy of
`SelectExists.stable_C_of_dvec`). -/
theorem stable_C_of_dvec' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (path : ℕ → List (Fin n)) (e : ℕ → ℤ) (M : ℕ) (w : Fin n → Vec n)
    (hw : ∀ m, M ≤ m → ∀ i, coxPow (companion_isUnitri B0) (e m) *ᵥ dvec B0 (path m) i = w i) :
    ∀ m, M ≤ m → coxPow (companion_isUnitri B0) (e m) * (seedOf B0 (path m)).C =
      coxPow (companion_isUnitri B0) (e M) * (seedOf B0 (path M)).C := by
  intro m hm
  set U := companion B0
  have hV : ∀ m', M ≤ m' → coxPow (companion_isUnitri B0) (e m') * dualBasis B0 (path m') =
      Matrix.of fun r i => w i r := by
    intro m' hm'
    ext r i
    have := congrFun (hw m' hm' i) r
    rw [Matrix.of_apply, ← this]
    simp [mulVec, dotProduct, mul_apply, dvec]
  have hkey : ∀ m', M ≤ m' → (Matrix.of fun r i => w i r)ᵀ * U *
      (coxPow (companion_isUnitri B0) (e m') * (seedOf B0 (path m')).C) = 1 := by
    intro m' hm'
    rw [← hV m' hm', transpose_mul]
    have hpres := coxPow_preserves (companion_isUnitri B0) (e m')
    calc (dualBasis B0 (path m'))ᵀ * (coxPow (companion_isUnitri B0) (e m'))ᵀ * U *
          (coxPow (companion_isUnitri B0) (e m') * (seedOf B0 (path m')).C)
        = (dualBasis B0 (path m'))ᵀ *
          ((coxPow (companion_isUnitri B0) (e m'))ᵀ * U * coxPow (companion_isUnitri B0) (e m')) *
          (seedOf B0 (path m')).C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hpres]; exact dualBasis_spec hskew hup _
  set A := (Matrix.of fun r i => w i r)ᵀ * U
  have h1 := hkey m hm
  have h2' := mul_eq_one_comm.1 (hkey M le_rfl)
  calc coxPow (companion_isUnitri B0) (e m) * (seedOf B0 (path m)).C
      = (coxPow (companion_isUnitri B0) (e M) * (seedOf B0 (path M)).C * A) *
        (coxPow (companion_isUnitri B0) (e m) * (seedOf B0 (path m)).C) := by
        rw [h2', Matrix.one_mul]
    _ = coxPow (companion_isUnitri B0) (e M) * (seedOf B0 (path M)).C := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]

section Shift

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hT : TclassSep B0)
include hskew hup hT

/-- The `C`-matrices at the re-rooted seeds satisfy `Φ^m C = const` for large `m` (replaces
`ClusterStab.stable_C`). -/
theorem stable_C' (ks : List (Fin n)) : ∃ M : ℕ, ∀ m, M ≤ m →
    coxPow (companion_isUnitri B0) (m : ℤ) * (seedOf B0 ((srcRep' n m).reverse ++ ks)).C =
      coxPow (companion_isUnitri B0) (M : ℤ) * (seedOf B0 ((srcRep' n M).reverse ++ ks)).C := by
  obtain ⟨M, w, hw⟩ := stable_dvec' hskew hup hT ks
  exact ⟨M, stable_C_of_dvec' hskew hup (fun m => (srcRep' n m).reverse ++ ks) (fun m => m) M w hw⟩

/-- Mirror for the `λ₊` side: `Φ^{-m} C` at the seeds `srcRep' m ++ ks` is eventually constant
(replaces `SelectExists.stable_C_plus`). -/
theorem stable_C_plus' (ks : List (Fin n)) : ∃ M : ℕ, ∀ m, M ≤ m →
    coxPow (companion_isUnitri B0) (-(m : ℤ)) * (seedOf B0 (srcRep' n m ++ ks)).C =
      coxPow (companion_isUnitri B0) (-(M : ℤ)) * (seedOf B0 (srcRep' n M ++ ks)).C := by
  obtain ⟨M, w, hw⟩ := stable_dvec_plus' hskew hup hT ks
  exact ⟨M, stable_C_of_dvec' hskew hup (fun m => srcRep' n m ++ ks) (fun m => -(m : ℤ)) M w hw⟩

/-- **Lemma `tau-shift`** (writeup Section `sec:tauproof`), from `TclassSep B⁰`: the statement of
`tauShift`, with `t' = (srcRep' M).reverse ++ ks` and `t'_k = (srcRep' (M + k)).reverse ++ ks`. -/
theorem tauShift_of_tclassSep (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B0 ks').B = relabel π (seedOf B0 ks).B ∧
      ∀ k : ℕ, ∃ ksk : List (Fin n),
        (seedOf B0 ksk).C = coxPow (companion_isUnitri B0) (-(k : ℤ)) * (seedOf B0 ks').C ∧
        (seedOf B0 ksk).B = (seedOf B0 ks').B := by
  obtain ⟨M, hM⟩ := stable_C' hskew hup hT ks
  have hBre := fun m => seedOf_revRep_append_B hskew hup m ks
  refine ⟨(srcRep' n M).reverse ++ ks, 1, by rw [hBre, relabel_one], fun k => ?_⟩
  refine ⟨(srcRep' n (M + k)).reverse ++ ks, ?_, by rw [hBre, hBre]⟩
  have h := hM (M + k) (by omega)
  have hinv := (coxPow_inv (companion_isUnitri B0) ((M + k : ℕ) : ℤ)).1
  calc (seedOf B0 ((srcRep' n (M + k)).reverse ++ ks)).C
      = coxPow (companion_isUnitri B0) (-((M + k : ℕ) : ℤ)) *
        (coxPow (companion_isUnitri B0) ((M + k : ℕ) : ℤ) *
          (seedOf B0 ((srcRep' n (M + k)).reverse ++ ks)).C) := by
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    _ = coxPow (companion_isUnitri B0) (-(k : ℤ)) *
          (seedOf B0 ((srcRep' n M).reverse ++ ks)).C := by
        rw [h, ← Matrix.mul_assoc, coxPow_mul_coxPow']
        congr 2; push_cast; ring

end Shift

end QuiverMutation
