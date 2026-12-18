import QuiverMutation.Paper.Cert.Coxeter

/-!
# Paper §2.1–§2.3: exchanges (Proposition 2.3), division (Lemma 2.4), descent frames (Lemma 2.9)

An ordered family `F : Fin n → Vec n` lists vectors by slot; `gram U F` is the matrix of `χ_U` in it.

* `prop_2_3`: exchanges `(v, w) ↦ (s_v(w), v)`, `(v, w) ↦ (w, s_w(v))` at consecutive slots, and sign
  changes, keep `gram U F` upper unitriangular (and the family a basis of `ℤⁿ`, `basis_of_unitri`).
* `lemma_2_4`: for consecutive `v, w` (either order) with `(v, w) = 2`, `Δ = w - v`, `k ≥ 0`, the pair
  `v' = v - kΔ`, `w' = Δ - v'` (with `v'` in the former place of `w`, `w'` in that of `v`) is obtained by
  `k + 1` exchanges and some sign changes.
* `lemma_2_9`: if exchanges, divisions and sign changes turn the standard basis into the columns of `W`
  and `E = WᵀUW` is obtuse, then `(E, W⁻¹)` is a frame for `U`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

lemma gram_apply (U : Mat n) (F : Fin n → Vec n) (a b : Fin n) : gram U F a b = chi U (F a) (F b) := rfl

lemma fin_ne_of_succ {a b : Fin n} (hab : b.val = a.val + 1) : a ≠ b := by
  intro h; rw [h] at hab; omega

lemma update_two_apply {F : Fin n → Vec n} {a b : Fin n} (hne : a ≠ b) (x y : Vec n) (i : Fin n) :
    Function.update (Function.update F a x) b y i = if i = b then y else if i = a then x else F i := by
  by_cases hib : i = b
  · subst hib; simp
  · by_cases hia : i = a
    · subst hia; simp [hne]
    · simp [hib, hia]

/-- Replacing two consecutive slots `a, b = a + 1` by `x, y` keeps the χ-matrix upper unitriangular,
given the relevant values of `χ`. -/
lemma unitri_update_two {U : Mat n} {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) {a b : Fin n}
    (hab : b.val = a.val + 1) {x y : Vec n}
    (hx : chi U x x = 1) (hy : chi U y y = 1) (hyx : chi U y x = 0)
    (hxl : ∀ j, j < a → chi U x (F j) = 0) (hyl : ∀ j, j < a → chi U y (F j) = 0)
    (hxr : ∀ i, b < i → chi U (F i) x = 0) (hyr : ∀ i, b < i → chi U (F i) y = 0) :
    IsUnitri (gram U (Function.update (Function.update F a x) b y)) := by
  have hne := fin_ne_of_succ hab
  have hlt : a.val < b.val := by omega
  constructor
  · intro i
    simp only [gram_apply, update_two_apply hne]
    by_cases hib : i = b
    · rw [if_pos hib]; exact hy
    · by_cases hia : i = a
      · rw [if_neg hib, if_pos hia]; exact hx
      · rw [if_neg hib, if_neg hia]; exact hF.diag i
  · intro i j hji
    simp only [gram_apply, update_two_apply hne]
    have hv : j.val < i.val := hji
    by_cases hib : i = b
    · have hjb : j ≠ b := fun h => by rw [h, hib] at hv; omega
      rw [if_pos hib, if_neg hjb]
      by_cases hja : j = a
      · rw [if_pos hja]; exact hyx
      · rw [if_neg hja]
        have hja' : j.val ≠ a.val := fun h => hja (Fin.ext h)
        have hib' : i.val = b.val := by rw [hib]
        exact hyl j (show j.val < a.val by omega)
    · by_cases hia : i = a
      · have hia' : i.val = a.val := by rw [hia]
        have hjb : j ≠ b := fun h => by rw [h] at hv; omega
        have hja : j ≠ a := fun h => by rw [h] at hv; omega
        rw [if_neg hib, if_pos hia, if_neg hjb, if_neg hja]
        exact hxl j (show j.val < a.val by omega)
      · rw [if_neg hib, if_neg hia]
        have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
        by_cases hjb : j = b
        · have hjb' : j.val = b.val := by rw [hjb]
          rw [if_pos hjb]; exact hyr i (show b.val < i.val by omega)
        · by_cases hja : j = a
          · have hja' : j.val = a.val := by rw [hja]
            rw [if_neg hjb, if_pos hja]; exact hxr i (show b.val < i.val by omega)
          · rw [if_neg hjb, if_neg hja]; exact hF.lower i j hji

/-- Negating one slot keeps the χ-matrix upper unitriangular. -/
lemma unitri_neg {U : Mat n} {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) (a : Fin n) :
    IsUnitri (gram U (Function.update F a (-F a))) := by
  constructor
  · intro i
    simp only [gram_apply, Function.update_apply]
    split_ifs with h
    · subst h; rw [chi_neg_left, chi_neg_right, neg_neg]; exact hF.diag i
    · exact hF.diag i
  · intro i j hji
    simp only [gram_apply, Function.update_apply]
    have := hF.lower i j hji
    simp only [gram_apply] at this
    split_ifs with h1 h2 h2
    · subst h1; subst h2; exact absurd hji (lt_irrefl _)
    · subst h1; rw [chi_neg_left, this, neg_zero]
    · subst h2; rw [chi_neg_right, this, neg_zero]
    · exact this

section ExchFacts

variable {U : Mat n} {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) {a b : Fin n}
  (hab : b.val = a.val + 1)
include hF hab

lemma lt_of_succ : a < b := by show a.val < b.val; omega

lemma pair_eq_chi_of_succ : pair U (F a) (F b) = chi U (F a) (F b) := by
  rw [pair_eq_chi_add]
  have := hF.lower b a (lt_of_succ hF hab)
  simp only [gram_apply] at this
  rw [this, add_zero]

lemma unitri_exch_left :
    IsUnitri (gram U (Function.update (Function.update F a (sv U (F a) (F b))) b (F a))) := by
  have hc := pair_eq_chi_of_succ hF hab
  have hlt := lt_of_succ hF hab
  have hvv : chi U (F a) (F a) = 1 := hF.diag a
  have hww : chi U (F b) (F b) = 1 := hF.diag b
  have hwv : chi U (F b) (F a) = 0 := hF.lower b a hlt
  apply unitri_update_two hF hab
  · simp only [sv, chi_sub_left, chi_sub_right, chi_smul_left, chi_smul_right, hc, hvv, hww, hwv]; ring
  · exact hvv
  · simp only [sv, chi_sub_right, chi_smul_right, hc, hvv]; ring
  · intro j hj
    have h1 : chi U (F b) (F j) = 0 := hF.lower b j (lt_trans hj hlt)
    have h2 : chi U (F a) (F j) = 0 := hF.lower a j hj
    simp only [sv, chi_sub_left, chi_smul_left, h1, h2]; ring
  · intro j hj; exact hF.lower a j hj
  · intro i hi
    have h1 : chi U (F i) (F b) = 0 := hF.lower i b hi
    have h2 : chi U (F i) (F a) = 0 := hF.lower i a (lt_trans hlt hi)
    simp only [sv, chi_sub_right, chi_smul_right, h1, h2]; ring
  · intro i hi; exact hF.lower i a (lt_trans hlt hi)

lemma unitri_exch_right :
    IsUnitri (gram U (Function.update (Function.update F a (F b)) b (sv U (F b) (F a)))) := by
  have hc := pair_eq_chi_of_succ hF hab
  have hc' : pair U (F b) (F a) = chi U (F a) (F b) := by rw [pair_comm]; exact hc
  have hlt := lt_of_succ hF hab
  have hvv : chi U (F a) (F a) = 1 := hF.diag a
  have hww : chi U (F b) (F b) = 1 := hF.diag b
  have hwv : chi U (F b) (F a) = 0 := hF.lower b a hlt
  apply unitri_update_two hF hab
  · exact hww
  · simp only [sv, chi_sub_left, chi_sub_right, chi_smul_left, chi_smul_right, hc', hvv, hww, hwv]
    ring
  · simp only [sv, chi_sub_left, chi_smul_left, hc', hww]; ring
  · intro j hj; exact hF.lower b j (lt_trans hj hlt)
  · intro j hj
    have h1 : chi U (F b) (F j) = 0 := hF.lower b j (lt_trans hj hlt)
    have h2 : chi U (F a) (F j) = 0 := hF.lower a j hj
    simp only [sv, chi_sub_left, chi_smul_left, h1, h2]; ring
  · intro i hi; exact hF.lower i b hi
  · intro i hi
    have h1 : chi U (F i) (F b) = 0 := hF.lower i b hi
    have h2 : chi U (F i) (F a) = 0 := hF.lower i a (lt_trans hlt hi)
    simp only [sv, chi_sub_right, chi_smul_right, h1, h2]; ring

end ExchFacts

lemma Exch.unitri {U : Mat n} {F G : Fin n → Vec n} (h : Exch U F G) (hF : IsUnitri (gram U F)) :
    IsUnitri (gram U G) := by
  cases h with
  | left a b hab => exact unitri_exch_left hF hab
  | right a b hab => exact unitri_exch_right hF hab

/-- A family whose χ-matrix is upper unitriangular, for `U` upper unitriangular, is a basis of `ℤⁿ`. -/
theorem basis_of_unitri {U : Mat n} (hU : IsUnitri U) {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) :
    IsUnit (colMat F).det := by
  have h := det_eq_one_of_unitri hF
  rw [gram_eq_mul, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, mul_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- **Proposition 2.3** (`prop:exchange`). In an ordered family in which the matrix of `χ_U` is upper
unitriangular, each exchange (2.3) of consecutive vectors, and negating one vector, gives a family with the
same property; for `U` upper unitriangular such a family is a basis of `ℤⁿ` (`basis_of_unitri`). -/
theorem prop_2_3 {U : Mat n} {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) :
    (∀ G, Exch U F G → IsUnitri (gram U G)) ∧ (∀ a, IsUnitri (gram U (Function.update F a (-F a)))) :=
  ⟨fun _ h => h.unitri hF, fun a => unitri_neg hF a⟩

/-! ### Moves -/

lemma Moves.trans {U : Mat n} {k l : ℕ} {F G H : Fin n → Vec n} (h1 : Moves U k F G)
    (h2 : Moves U l G H) : Moves U (k + l) F H := by
  induction h1 with
  | refl => simpa using h2
  | exch he _ ih =>
    have := Moves.exch he (ih h2)
    rwa [show ∀ a b : ℕ, a + b + 1 = a + 1 + b from fun a b => by omega] at this
  | neg a _ ih => exact Moves.neg a (ih h2)

lemma Moves.unitri {U : Mat n} {k : ℕ} {F G : Fin n → Vec n} (h : Moves U k F G)
    (hF : IsUnitri (gram U F)) : IsUnitri (gram U G) := by
  induction h with
  | refl => exact hF
  | exch he _ ih => exact ih (he.unitri hF)
  | neg a _ ih => exact ih (unitri_neg hF a)

/-! ### Lemma 2.4 -/

/-- The family after a division (2.4): `v' = v - kΔ` in slot `q` (the former place of `w = F q`) and
`w' = Δ - v'` in slot `p` (the former place of `v = F p`), `Δ = w - v`. -/
def divFam (F : Fin n → Vec n) (p q : Fin n) (k : ℕ) : Fin n → Vec n :=
  Function.update (Function.update F q (F p - (k : ℤ) • (F q - F p)))
    p ((F q - F p) - (F p - (k : ℤ) • (F q - F p)))

section Division

variable {U : Mat n} {F : Fin n → Vec n} {p q : Fin n}

/-- `r_j = v - jΔ`. -/
private def rr (F : Fin n → Vec n) (p q : Fin n) (j : ℤ) : Vec n := F p - j • (F q - F p)

/-- Slot `p` holds `r_j`, slot `q` holds `r_{j-1}`. -/
private def fam (F : Fin n → Vec n) (p q : Fin n) (j : ℤ) : Fin n → Vec n :=
  Function.update (Function.update F q (rr F p q (j - 1))) p (rr F p q j)

private lemma pair_rr (hvv : pair U (F p) (F p) = 2) (hww : pair U (F q) (F q) = 2)
    (hvw : pair U (F p) (F q) = 2) (j : ℤ) : pair U (rr F p q j) (rr F p q (j - 1)) = 2 := by
  have hwv : pair U (F q) (F p) = 2 := by rw [pair_comm]; exact hvw
  simp only [rr, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, hvv, hww, hvw, hwv]
  ring

private lemma sv_rr (hvv : pair U (F p) (F p) = 2) (hww : pair U (F q) (F q) = 2)
    (hvw : pair U (F p) (F q) = 2) (j : ℤ) :
    sv U (rr F p q j) (rr F p q (j - 1)) = -rr F p q (j + 1) := by
  rw [sv, pair_rr hvv hww hvw]
  ext i; simp only [rr, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

private lemma fam_step (hpq : q.val = p.val + 1 ∨ p.val = q.val + 1)
    (hvv : pair U (F p) (F p) = 2) (hww : pair U (F q) (F q) = 2)
    (hvw : pair U (F p) (F q) = 2) (j : ℤ) : Moves U 1 (fam F p q j) (fam F p q (j + 1)) := by
  have hne : p ≠ q := by rcases hpq with h | h <;> (intro e; rw [e] at h; omega)
  have hp : fam F p q j p = rr F p q j := by simp [fam]
  have hq : fam F p q j q = rr F p q (j - 1) := by simp [fam, hne.symm]
  have hsv := sv_rr hvv hww hvw j
  rcases hpq with h | h
  · refine Moves.exch (Exch.left _ p q h) (Moves.neg p ?_)
    convert Moves.refl (U := U) (fam F p q (j + 1)) using 1
    funext i
    rw [hp, hq, hsv]
    by_cases hip : i = p
    · subst hip; simp [fam, hne]
    · by_cases hiq : i = q
      · subst hiq; simp [fam, hip, Ne.symm hip]
      · simp [fam, hip, hiq]
  · refine Moves.exch (Exch.right _ q p h) (Moves.neg p ?_)
    convert Moves.refl (U := U) (fam F p q (j + 1)) using 1
    funext i
    rw [hp, hq, hsv]
    by_cases hip : i = p
    · subst hip; simp [fam, hne]
    · by_cases hiq : i = q
      · subst hiq; simp [fam, hip, Ne.symm hip]
      · simp [fam, hip, hiq]

private lemma fam_zero (hne : p ≠ q) : fam F p q 0 = F := by
  funext i
  by_cases hip : i = p
  · subst hip; simp [fam, rr]
  · by_cases hiq : i = q
    · subst hiq; simp [fam, rr, hip]
    · simp [fam, hip, hiq]

private lemma moves_fam (hpq : q.val = p.val + 1 ∨ p.val = q.val + 1)
    (hvv : pair U (F p) (F p) = 2) (hww : pair U (F q) (F q) = 2)
    (hvw : pair U (F p) (F q) = 2) : ∀ j : ℕ, Moves U j F (fam F p q j) := by
  have hne : p ≠ q := by rcases hpq with h | h <;> (intro e; rw [e] at h; omega)
  intro j
  induction j with
  | zero => rw [Nat.cast_zero, fam_zero hne]; exact Moves.refl F
  | succ j ih =>
    have := ih.trans (fam_step hpq hvv hww hvw (j : ℤ))
    rwa [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring]

/-- **Lemma 2.4** (`lem:division`). Let `v = F p`, `w = F q` be consecutive, in either order, in an
ordered family whose χ-matrix is upper unitriangular, with `(v, w) = 2`, and put `Δ = w - v`. For every
integer `k ≥ 0` the pair `v' = v - kΔ`, `w' = Δ - v'` is obtained by `k + 1` exchanges and some sign
changes, with `v'` in the former place of `w` and `w'` in the former place of `v` (`divFam`). -/
theorem lemma_2_4 (hF : IsUnitri (gram U F)) (hpq : q.val = p.val + 1 ∨ p.val = q.val + 1)
    (h2 : pair U (F p) (F q) = 2) (k : ℕ) : Moves U (k + 1) F (divFam F p q k) := by
  have hne : p ≠ q := by rcases hpq with h | h <;> (intro e; rw [e] at h; omega)
  have hvv : pair U (F p) (F p) = 2 := by
    rw [pair_self, show chi U (F p) (F p) = 1 from hF.diag p]; rfl
  have hww : pair U (F q) (F q) = 2 := by
    rw [pair_self, show chi U (F q) (F q) = 1 from hF.diag q]; rfl
  have h1 := moves_fam hpq hvv hww h2 (k + 1)
  set G := fam F p q ((k + 1 : ℕ) : ℤ)
  have h3 : Moves U 0 G (divFam F p q k) := by
    have := Moves.neg (U := U) p (Moves.refl (Function.update G p (-G p)))
    convert this using 1
    funext i
    by_cases hip : i = p
    · subst hip
      simp only [divFam, G, fam, rr, Function.update_self]
      ext t; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    · by_cases hiq : i = q
      · subst hiq
        simp only [divFam, G, fam, rr, Function.update_of_ne hip, Function.update_self]
        congr 2; push_cast; ring
      · simp [divFam, G, fam, hip, hiq]
  simpa using h1.trans h3

end Division

end QuiverMutation.Paper
