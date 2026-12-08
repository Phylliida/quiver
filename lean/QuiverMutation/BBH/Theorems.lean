import QuiverMutation.BBH.Orbit

/-!
# Beineke–Brüstle–Hille: the orbit theorems

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213).

"Cluster-cyclic" for the triple `(x, y, z) ∈ ℤ³_{≥0}` means `¬ MutationAcyclic (cycQ x y z)`; the
`Γ̄`-orbit of `t` is `{t' | GammaOrbit t t'}` (see `Orbit.lean`).

* `bbh_lemma_5_2a/b/c` — Lemma 5.2: on `F ∩ ℤ³` the Markov constant is `4`, `0` or negative;
  `F ∩ V(0) = {(3,3,3)}`, `F ∩ V(4) = {(x, x, 2) | x ≥ 2}`.
* `bbh_thm_1_2_3` — Thm 1.2 (1) ⇔ (3); `bbh_thm_1_2_5` — Thm 1.2 (1) ⇔ (5);
  `bbh_lemma_3_3b` — Lemma 3.3 b).
* `bbh_acyclic_iff_orbit_nonpos` — §2: cluster-acyclic iff the `Γ̄`-orbit has a triple with a
  non-positive entry.
* `bbh_lemma_2_1a/c/d/e/f` — Lemma 2.1 a), c), d), e), f).
* `bbh_cor_1_3_2` — Cor. 1.3 (2): the only finite cluster-cyclic orbit is that of `(2, 2, 2)`.
* `bbh_infinitely_many_orbits_four` — §1: `C = 4` has infinitely many integral orbits.
-/

namespace QuiverMutation.BBH

open QuiverMutation

/-! ### Lemma 5.2 -/

/-- The estimate behind Lemma 5.2: on `F` with `z ≥ 3`, `C ≤ 0`, with equality only at `(3,3,3)`. -/
lemma markovC_inF_ge_three {x y z : ℤ} (h1 : y ≤ x) (h2 : z ≤ y) (h3 : 3 ≤ z)
    (h4 : x ≤ y * z - x) : markovC x y z ≤ 0 ∧ (markovC x y z = 0 → x = 3 ∧ y = 3 ∧ z = 3) := by
  have hid : 2 * markovC x y z = (x - y) * (2 * x - y * z) - (z - 2) * (x * y + y ^ 2 - 2 * z ^ 2)
      + 2 * z ^ 2 * (3 - z) := by unfold markovC; ring
  have E1 : (x - y) * (2 * x - y * z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have E3 : 0 ≤ (z - 2) * (x * y + y ^ 2 - 2 * z ^ 2) := mul_nonneg (by linarith) (by nlinarith)
  have E4 : 2 * z ^ 2 * (3 - z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine ⟨by linarith, fun hC => ?_⟩
  have e4 : 2 * z ^ 2 * (3 - z) = 0 := by linarith
  have hz : z = 3 := by
    rcases mul_eq_zero.1 e4 with h | h
    · nlinarith
    · linarith
  subst hz
  have e3 : (3 - 2) * (x * y + y ^ 2 - 2 * 3 ^ 2) = 0 := by linarith
  have hy : y = 3 := by nlinarith
  subst hy
  refine ⟨by nlinarith, rfl, rfl⟩

/-- **BBH Lemma 5.2 a).** If `(x, y, z) ∈ F ∩ ℤ³` then `C(x, y, z) = 4`, `C(x, y, z) = 0` or
`C(x, y, z) < 0`. -/
theorem bbh_lemma_5_2a {t : Tri} (h : InF t) : markovT t = 4 ∨ markovT t = 0 ∨ markovT t < 0 := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [markovT_mk] at *
  rcases eq_or_lt_of_le h3 with hz | hz
  · subst hz
    have : x = y := by linarith
    subst this; left; unfold markovC; ring
  · have := markovC_inF_ge_three h1 h2 (by omega) h4
    right; rcases eq_or_lt_of_le this.1 with h | h
    · left; exact h
    · right; exact h

/-- **BBH Lemma 5.2 b).** `F ∩ ℤ³ ∩ V(0) = {(3, 3, 3)}`. -/
theorem bbh_lemma_5_2b (t : Tri) : (InF t ∧ markovT t = 0) ↔ t = (3, 3, 3) := by
  constructor
  · rintro ⟨h, hC⟩
    obtain ⟨x, y, z⟩ := t
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [markovT_mk] at *
    rcases eq_or_lt_of_le h3 with hz | hz
    · subst hz
      have : x = y := by linarith
      subst this; unfold markovC at hC; nlinarith
    · obtain ⟨rfl, rfl, rfl⟩ := (markovC_inF_ge_three h1 h2 (by omega) h4).2 hC
      rfl
  · rintro rfl; refine ⟨by simp, by simp [markovC]⟩

/-- **BBH Lemma 5.2 c).** `F ∩ ℤ³ ∩ V(4) = {(x, x, 2) | x ∈ ℤ_{≥2}}`. -/
theorem bbh_lemma_5_2c (t : Tri) : (InF t ∧ markovT t = 4) ↔ ∃ x : ℤ, 2 ≤ x ∧ t = (x, x, 2) := by
  constructor
  · rintro ⟨h, hC⟩
    obtain ⟨x, y, z⟩ := t
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [markovT_mk] at *
    rcases eq_or_lt_of_le h3 with hz | hz
    · subst hz
      have : x = y := by linarith
      subst this; exact ⟨x, h2, rfl⟩
    · have := (markovC_inF_ge_three h1 h2 (by omega) h4).1
      omega
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simp only [inF_mk]; refine ⟨le_rfl, hx, le_rfl, by linarith⟩, ?_⟩
    simp only [markovT_mk]; unfold markovC; ring

/-! ### Theorem 1.2 (3) and (5) -/

lemma inST_iff_not_mutationAcyclic {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    InST (x, y, z) ↔ ¬ MutationAcyclic (cycQ x y z) := by
  rw [bbh_thm_1_2 x y z hx hy hz]; rfl

/-- If some entry of a non-negative triple is `≤ 1`, the Markov constant is `≥ 0`. -/
lemma markovC_nonneg_of_small {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ 1 ∨ y ≤ 1 ∨ z ≤ 1) : 0 ≤ markovC x y z := by
  unfold markovC
  rcases h with h | h | h
  · interval_cases x <;> nlinarith [sq_nonneg (y - z)]
  · interval_cases y <;> nlinarith [sq_nonneg (x - z)]
  · interval_cases z <;> nlinarith [sq_nonneg (x - y)]

lemma inST_three : InST (3, 3, 3) := ⟨by norm_num, by norm_num, by norm_num, by simp [markovC]⟩

lemma inST_two_u_u {u : ℤ} (hu : 2 ≤ u) : InST (2, u, u) :=
  ⟨le_rfl, hu, hu, by simp only [markovC]; nlinarith⟩

lemma isPerm_cyc (a b c : ℤ) : IsPerm (a, b, c) (b, c, a) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
lemma isPerm_cyc2 (a b c : ℤ) : IsPerm (a, b, c) (c, a, b) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
lemma isPerm_swap13 (a b c : ℤ) : IsPerm (a, b, c) (c, b, a) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- **BBH Theorem 1.2, (1) ⇔ (3).** For `x, y, z ≥ 0`, the triple `(x, y, z)` is cluster-cyclic iff
`C(x, y, z) < 0`, or `C(x, y, z) = 0` and `(x, y, z) ∈ Γ̄(3, 3, 3)`, or `C(x, y, z) = 4` and
`(x, y, z) ∈ Γ̄(2, u, u)` for some `u ≥ 2`. -/
theorem bbh_thm_1_2_3 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ¬ MutationAcyclic (cycQ x y z) ↔
      markovC x y z < 0 ∨ (markovC x y z = 0 ∧ GammaOrbit (3, 3, 3) (x, y, z)) ∨
      (markovC x y z = 4 ∧ ∃ u : ℤ, 2 ≤ u ∧ GammaOrbit (2, u, u) (x, y, z)) := by
  rw [← inST_iff_not_mutationAcyclic hx hy hz]
  constructor
  · intro hS
    obtain ⟨f, hof, hf⟩ := exists_inF_of_inST hS
    have hC : markovT f = markovC x y z := bbh_lemma_3_1 hof
    rcases bbh_lemma_5_2a hf with h4 | h0 | hneg
    · obtain ⟨u, hu, rfl⟩ := (bbh_lemma_5_2c f).1 ⟨hf, h4⟩
      right; right
      refine ⟨by rw [← hC, h4], u, hu, ?_⟩
      exact (isPerm_cyc 2 u u).gammaOrbit.trans hof.symm
    · have := (bbh_lemma_5_2b f).1 ⟨hf, h0⟩
      subst this
      right; left
      exact ⟨by rw [← hC, h0], hof.symm⟩
    · left; rw [← hC]; exact hneg
  · rintro (hneg | ⟨-, ho⟩ | ⟨-, u, hu, ho⟩)
    · have h2 : 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z := by
        by_contra hc
        have := markovC_nonneg_of_small hx hy hz (by omega)
        omega
      show InS x y z
      exact ⟨h2.1, h2.2.1, h2.2.2, by omega⟩
    · exact inST_three.orbit ho
    · exact (inST_two_u_u hu).orbit ho

/-- **BBH Theorem 1.2, (1) ⇔ (5).** For `x, y, z ≥ 0`, the triple `(x, y, z)` is cluster-cyclic iff
`x, y, z ≥ 2` and its `Γ̄`-orbit contains a unique element `f(x, y, z) = (x', y', z')` of the
fundamental domain `F` (`x' ≥ y' ≥ z' ≥ 2` and `y'z' − x' ≥ x'`, BBH §5). -/
theorem bbh_thm_1_2_5 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ¬ MutationAcyclic (cycQ x y z) ↔
      2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ ∃! f : Tri, GammaOrbit (x, y, z) f ∧ InF f := by
  rw [← inST_iff_not_mutationAcyclic hx hy hz]
  constructor
  · intro hS
    obtain ⟨f, hof, hf⟩ := exists_inF_of_inST hS
    refine ⟨hS.1, hS.2.1, hS.2.2.1, f, ⟨hof, hf⟩, fun g ⟨hog, hg⟩ => ?_⟩
    exact (inF_unique hf hg (hof.symm.trans hog)).symm
  · rintro ⟨-, -, -, f, ⟨hof, hf⟩, -⟩
    exact hf.inST.orbit hof.symm

/-- **BBH Lemma 3.3 b).** If the triple `(x, y, z) ∈ ℤ³_{≥0}` is cluster-cyclic, then `C(x, y, z) < 4`,
or `C(x, y, z) = 4` and the triple is in the `Γ̄`-orbit of `(u, u, 2)` for some `u ≥ 2`. -/
theorem bbh_lemma_3_3b (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ¬ MutationAcyclic (cycQ x y z)) :
    markovC x y z < 4 ∨ (markovC x y z = 4 ∧ ∃ u : ℤ, 2 ≤ u ∧ GammaOrbit (u, u, 2) (x, y, z)) := by
  rcases (bbh_thm_1_2_3 x y z hx hy hz).1 h with h | ⟨h, -⟩ | ⟨h, u, hu, ho⟩
  · left; omega
  · left; omega
  · right
    refine ⟨h, u, hu, ?_⟩
    have : GammaOrbit (u, u, 2) (2, u, u) := (isPerm_cyc2 u u 2).gammaOrbit
    exact this.trans ho

/-! ### §2: cluster-acyclic iff some triple of the orbit has a non-positive entry -/

lemma NotS.comm12 {a b c : ℤ} (h : NotS a b c) : NotS b a c := by
  unfold NotS at *; rw [markovC_comm12]; omega

lemma NotS.swap13 {a b c : ℤ} (h : NotS a b c) : NotS c b a := by
  unfold NotS at *
  have : markovC c b a = markovC a b c := by unfold markovC; ring
  rw [this]; omega

lemma orbit_descent_step (N : ℤ) {a b c : ℤ}
    (IH : ∀ a' b' c' : ℤ, a' + b' + c' < N → 0 < a' → 0 < b' → 0 < c' → NotS a' b' c' →
      ∃ t', GammaOrbit (a', b', c') t' ∧ (t'.1 ≤ 0 ∨ t'.2.1 ≤ 0 ∨ t'.2.2 ≤ 0))
    (hN : a + b + c ≤ N) (hba : b ≤ a) (hca : c ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hcond : NotS a b c) :
    ∃ t', GammaOrbit (a, b, c) t' ∧ (t'.1 ≤ 0 ∨ t'.2.1 ≤ 0 ∨ t'.2.2 ≤ 0) := by
  have hg : GammaOrbit (a, b, c) (b * c - a, b, c) := (GammaGen.muStep 0 (a, b, c)).orbit
  by_cases hle : b * c - a ≤ 0
  · exact ⟨_, hg, Or.inl hle⟩
  · push Not at hle
    have hb2 : 2 ≤ b := by
      by_contra h'
      have : b = 1 := by omega
      subst this; omega
    have hc2 : 2 ≤ c := by
      by_contra h'
      have : c = 1 := by omega
      subst this; omega
    have hC : 4 < markovC a b c := by
      unfold NotS at hcond; rcases hcond with h | h | h | h <;> [omega; omega; omega; exact h]
    have hlt : b * c - a < a := by
      by_contra hge
      push Not at hge
      have := markovC_le_four_of_max hba hca hb2 hc2 (by linarith)
      omega
    obtain ⟨t', ho, ht'⟩ := IH _ _ _ (by linarith) hle hb hc
      (by unfold NotS; rw [markovC_vieta1]; omega)
    exact ⟨t', hg.trans ho, ht'⟩

/-- Triple-level Vieta descent: a positive triple outside `InS` has a triple with a non-positive
entry in its `Γ̄`-orbit. -/
lemma orbit_descent : ∀ (n : ℕ) (a b c : ℤ), a + b + c ≤ n → 0 < a → 0 < b → 0 < c →
    NotS a b c → ∃ t', GammaOrbit (a, b, c) t' ∧ (t'.1 ≤ 0 ∨ t'.2.1 ≤ 0 ∨ t'.2.2 ≤ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn ha hb hc hcond
    have IH : ∀ a' b' c' : ℤ, a' + b' + c' < (n : ℤ) → 0 < a' → 0 < b' → 0 < c' → NotS a' b' c' →
        ∃ t', GammaOrbit (a', b', c') t' ∧ (t'.1 ≤ 0 ∨ t'.2.1 ≤ 0 ∨ t'.2.2 ≤ 0) :=
      fun a' b' c' hlt ha' hb' hc' hc'' =>
        ih (a' + b' + c').toNat (by omega) a' b' c' (by omega) ha' hb' hc' hc''
    rcases le_total b a with hba | hab
    · rcases le_total c a with hca | hac
      · exact orbit_descent_step n IH hn hba hca hb hc hcond
      · -- `c` is the largest
        obtain ⟨t', ho, ht'⟩ := orbit_descent_step n IH (by linarith) (by linarith) hac hb ha
          hcond.swap13
        have hp : GammaOrbit (a, b, c) (c, b, a) := (isPerm_swap13 a b c).gammaOrbit
        exact ⟨t', hp.trans ho, ht'⟩
    · rcases le_total c b with hcb | hbc
      · -- `b` is the largest
        obtain ⟨t', ho, ht'⟩ := orbit_descent_step n IH (by linarith) hab hcb ha hc hcond.comm12
        exact ⟨t', (GammaGen.s12 (a, b, c)).orbit.trans ho, ht'⟩
      · obtain ⟨t', ho, ht'⟩ := orbit_descent_step n IH (by linarith) hbc (by linarith) hb ha
          hcond.swap13
        have hp : GammaOrbit (a, b, c) (c, b, a) := (isPerm_swap13 a b c).gammaOrbit
        exact ⟨t', hp.trans ho, ht'⟩

/-- **BBH §2.** A triple `(x, y, z) ∈ ℤ³_{≥0}` is cluster-acyclic precisely when its `Γ̄`-orbit
contains a triple with a non-positive entry. -/
theorem bbh_acyclic_iff_orbit_nonpos (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    MutationAcyclic (cycQ x y z) ↔
      ∃ t : Tri, GammaOrbit (x, y, z) t ∧ (t.1 ≤ 0 ∨ t.2.1 ≤ 0 ∨ t.2.2 ≤ 0) := by
  constructor
  · intro h
    have hS : ¬ InST (x, y, z) := fun hS => (inST_iff_not_mutationAcyclic hx hy hz).1 hS h
    by_cases h0 : 0 < x ∧ 0 < y ∧ 0 < z
    · exact orbit_descent (x + y + z).toNat x y z (by omega) h0.1 h0.2.1 h0.2.2
        (notS_of_not_inS hS)
    · exact ⟨(x, y, z), GammaOrbit.refl _, by simp only; omega⟩
  · rintro ⟨t, ho, ht⟩
    by_contra h
    have := ((inST_iff_not_mutationAcyclic hx hy hz).2 h).orbit ho
    have := this.ge_two
    omega

/-! ### Lemma 2.1 -/

/-- The paper's condition `(M1)`: `t ≤ μ_i t` for all `i`. -/
def M1 (t : Tri) : Prop := ∀ k, 0 ≤ delta k t

/-- The paper's condition `(M2)`: `t ≤ μ_i t` for precisely two indices `i`. -/
def M2 (t : Tri) : Prop := ∃ k, delta k t < 0 ∧ ∀ j, j ≠ k → 0 ≤ delta j t

/-- The paper's condition `(M3)`: `t ≤ μ_i t` for at most one index `i`. -/
def M3 (t : Tri) : Prop := ∃ a b, a ≠ b ∧ delta a t < 0 ∧ delta b t < 0

lemma two_le_of_m1 {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hne : (x, y, z) ≠ (0, 0, 0))
    (h : M1 (x, y, z)) : 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [delta_zero, delta_one, delta_two] at h0 h1 h2
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc
  · interval_cases x
    · have : y = 0 := by nlinarith
      have : z = 0 := by nlinarith
      omega
    · have : y = 0 := by nlinarith
      subst this; nlinarith
  · interval_cases y
    · have : x = 0 := by nlinarith
      have : z = 0 := by nlinarith
      omega
    · have : x = 0 := by nlinarith
      subst this; nlinarith
  · interval_cases z
    · have : x = 0 := by nlinarith
      have : y = 0 := by nlinarith
      omega
    · have : x = 0 := by nlinarith
      subst this; nlinarith

/-- An `(M1)`-triple with entries `≥ 2` has `C ≤ 4` (the computation of Lemma 3.3). -/
lemma markovC_le_four_of_m1 {x y z : ℤ} (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) (hz2 : 2 ≤ z)
    (h0 : 0 ≤ y * z - 2 * x) (h1 : 0 ≤ x * z - 2 * y) (h2 : 0 ≤ x * y - 2 * z) :
    markovC x y z ≤ 4 := by
  rcases le_total y x with hxy | hxy <;> rcases le_total z x with hxz | hxz
  · exact markovC_le_four_of_max hxy hxz hy2 hz2 (by linarith)
  · rw [markovC_rot z x y]
    exact markovC_le_four_of_max hxz (by linarith) hx2 hy2 (by linarith)
  · rw [← markovC_comm12]; exact markovC_le_four_of_max hxy (by linarith) hx2 hz2 (by linarith)
  · rcases le_total z y with hyz | hyz
    · rw [← markovC_comm12]; exact markovC_le_four_of_max hxy hyz hx2 hz2 (by linarith)
    · rw [markovC_rot z x y]
      exact markovC_le_four_of_max hxz hyz hx2 hy2 (by linarith)

/-- **BBH Lemma 2.1 a).** Let `(x, y, z) ∈ ℤ³_{≥0}`, `(x, y, z) ≠ (0, 0, 0)`, satisfy `(M1)`. Then
`x, y, z ≥ 2` and the triple is cluster-cyclic; it is the unique triple of its `Γ`-orbit satisfying
`(M1)`, and all other triples of its `Γ`-orbit satisfy `(M2)`. -/
theorem bbh_lemma_2_1a {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hne : (x, y, z) ≠ (0, 0, 0)) (h : M1 (x, y, z)) :
    (2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z) ∧ ¬ MutationAcyclic (cycQ x y z) ∧
      (∀ t, MuOrbit (x, y, z) t → M1 t → t = (x, y, z)) ∧
      (∀ t, MuOrbit (x, y, z) t → t ≠ (x, y, z) → M2 t) := by
  have h2 := two_le_of_m1 hx hy hz hne h
  obtain ⟨hx2, hy2, hz2⟩ := h2
  have h0 := h 0; have h1 := h 1; have h2' := h 2
  simp only [delta_zero, delta_one, delta_two] at h0 h1 h2'
  have hS : InST (x, y, z) := ⟨hx2, hy2, hz2, markovC_le_four_of_m1 hx2 hy2 hz2 h0 h1 h2'⟩
  have hR : Reach (x, y, z) (x, y, z) := ⟨Relation.ReflTransGen.refl, h⟩
  refine ⟨⟨hx2, hy2, hz2⟩, (inST_iff_not_mutationAcyclic hx hy hz).1 hS, ?_, ?_⟩
  · intro t ho ht
    exact (reach_eq_of_muOrbit hS ho hR ⟨Relation.ReflTransGen.refl, ht⟩).symm
  · intro t ho hne'
    have htS : InST t := hS.orbit (MuOrbit.gammaOrbit ho)
    have hnT : ¬ M1 t := fun ht =>
      hne' (reach_eq_of_muOrbit hS ho hR ⟨Relation.ReflTransGen.refl, ht⟩).symm
    unfold M1 at hnT
    push Not at hnT
    obtain ⟨k, hk⟩ := hnT
    exact ⟨k, hk, fun j hj => (up_of_down htS.ge_two (Ne.symm hj) hk).le⟩

/-- **BBH Lemma 2.1 c).** If `(x, y, z) ∈ ℤ³_{≥0}` satisfies `(M3)`, then `min {x, y, z} < 2` and the
triple is cluster-acyclic. -/
theorem bbh_lemma_2_1c {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : M3 (x, y, z)) :
    min (min x y) z < 2 ∧ MutationAcyclic (cycQ x y z) := by
  have hmin : min (min x y) z < 2 := by
    by_contra hc
    simp only [min_lt_iff, not_or, not_lt] at hc
    obtain ⟨a, b, hab, ha, hb⟩ := h
    have := two_weak_decreases (t := (x, y, z)) ⟨hc.1.1, hc.1.2, hc.2⟩ hab ha.le hb.le
    omega
  exact ⟨hmin, (bbh_thm_1_1 x y z hx hy hz).2 (Or.inr hmin)⟩

/-- **BBH Lemma 2.1 d).** If one entry of `(x, y, z) ∈ ℤ³_{≥0}` equals `2`, the triple is
cluster-acyclic or it is (up to permutation) of the form `(u, u, 2)` with `u ≥ 2`. -/
theorem bbh_lemma_2_1d {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x = 2 ∨ y = 2 ∨ z = 2) :
    MutationAcyclic (cycQ x y z) ∨ ∃ u : ℤ, 2 ≤ u ∧ IsPerm (x, y, z) (u, u, 2) := by
  by_cases hA : MutationAcyclic (cycQ x y z)
  · exact Or.inl hA
  · right
    obtain ⟨hx2, hy2, hz2, hC⟩ := (bbh_thm_1_2 x y z hx hy hz).1 hA
    unfold markovC at hC
    rcases h with rfl | rfl | rfl
    · have : y = z := by nlinarith [sq_nonneg (y - z)]
      subst this
      exact ⟨y, hy2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · have : x = z := by nlinarith [sq_nonneg (x - z)]
      subst this
      exact ⟨x, hx2, Or.inr (Or.inr (Or.inl rfl))⟩
    · have : x = y := by nlinarith [sq_nonneg (x - y)]
      subst this
      exact ⟨x, hx2, Or.inl rfl⟩

/-- **BBH Lemma 2.1 e).** If `(x, y, z) ∈ ℤ³_{≥0}` is a fixed point of the `Γ`-action
(fixed by `μ₁, μ₂, μ₃`), then `C(x, y, z) = 0` and `(x, y, z) = (0, 0, 0)`, or `C(x, y, z) = 4` and
`(x, y, z) = (2, 2, 2)`. -/
theorem bbh_lemma_2_1e {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ k, mu k (x, y, z) = (x, y, z)) :
    (markovC x y z = 0 ∧ (x, y, z) = (0, 0, 0)) ∨ (markovC x y z = 4 ∧ (x, y, z) = (2, 2, 2)) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [mu_zero, mu_one, mu_two, Prod.mk.injEq, and_true, true_and] at h0 h1 h2
  rcases eq_or_lt_of_le hx with rfl | hx'
  · have hy0 : y = 0 := by nlinarith
    have hz0 : z = 0 := by nlinarith
    subst hy0 hz0; left; simp [markovC]
  · -- `x > 0`
    have hy' : 0 < y := by
      rcases eq_or_lt_of_le hy with rfl | h'
      · nlinarith
      · exact h'
    have hz' : 0 < z := by
      rcases eq_or_lt_of_le hz with rfl | h'
      · nlinarith
      · exact h'
    have hz2 : z = 2 := by
      have e : y * (z * z - 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 e with e | e
      · omega
      · nlinarith
    subst hz2
    have : x = y := by linarith
    subst this
    have : x = 2 := by nlinarith
    subst this
    right; simp [markovC]

/-- The action of a word `[a₁, …, a_l]` on triples: first `μ_{a₁}`, then `μ_{a₂}`, … (the element
`μ_{a_l} ⋯ μ_{a₁}` of `Γ`). -/
def act : List (Fin 3) → Tri → Tri
  | [], t => t
  | k :: w, t => act w (mu k t)

lemma tsum_mu (k : Fin 3) (t : Tri) : tsum (mu k t) = tsum t + delta k t := by
  unfold delta; ring

/-- Along a reduced word starting in an increasing direction, the entry sum strictly increases. -/
lemma tsum_lt_act : ∀ (w : List (Fin 3)) (k : Fin 3) (t : Tri), InST t →
    (k :: w).IsChain (· ≠ ·) → 0 < delta k t → tsum t < tsum (act (k :: w) t)
  | [], k, t, _, _, hk => by simp only [act]; rw [tsum_mu]; omega
  | j :: w, k, t, ht, hc, hk => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hkj, hc'⟩ := hc
    have ht1 : InST (mu k t) := ht.mu k
    have hdown : delta k (mu k t) < 0 := by rw [delta_mu]; omega
    have hup : 0 < delta j (mu k t) := up_of_down ht1.ge_two hkj hdown
    have := tsum_lt_act w j (mu k t) ht1 hc' hup
    simp only [act] at this ⊢
    rw [tsum_mu] at this
    omega

/-- **BBH Lemma 2.1 f).** `Γ` (the free product of three groups of order `2` generated by
`μ₁, μ₂, μ₃`) acts faithfully on `A³(ℤ)`: its elements are the reduced words (no two equal adjacent
letters), and the only reduced word acting trivially on `ℤ³` is the empty word. (Already the triple
`(5, 4, 3)` is moved by every non-empty reduced word.) -/
theorem bbh_lemma_2_1f (w : List (Fin 3)) (hred : w.IsChain (· ≠ ·)) (htriv : ∀ t, act w t = t) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons k w =>
    exfalso
    have hS : InST (5, 4, 3) := ⟨by norm_num, by norm_num, by norm_num, by simp [markovC]⟩
    have hk : 0 < delta k (5, 4, 3) := by
      rcases fin3_cases k with rfl | rfl | rfl <;> simp
    have := tsum_lt_act w k (5, 4, 3) hS hred hk
    rw [htriv] at this
    exact lt_irrefl _ this

/-! ### Corollary 1.3 (2) and infinitely many orbits for `C = 4` -/

/-- All entries are `≥ 2`. -/
def G2 (t : Tri) : Prop := 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2

/-- Every triple with entries `≥ 2` other than `(2, 2, 2)` has a strictly increasing direction. -/
lemma exists_up {t : Tri} (ht : G2 t) (hne : t ≠ (2, 2, 2)) : ∃ k, 0 < delta k t := by
  by_contra hc
  push Not at hc
  have e01 := two_weak_decreases ht (by decide : (0 : Fin 3) ≠ 1) (hc 0) (hc 1)
  have e02 := two_weak_decreases ht (by decide : (0 : Fin 3) ≠ 2) (hc 0) (hc 2)
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ : 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z := ht
  simp only [delta_zero, delta_one, delta_two] at e01 e02
  have hz2 := two_weak_core hx hy hz (by linarith) (by linarith)
  obtain ⟨-, h1⟩ := hz2
  have : z = 2 := by
    have e : y * (z * z - 4) = 0 := by nlinarith
    rcases mul_eq_zero.1 e with e | e
    · omega
    · nlinarith
  subst this
  have : x = y := by linarith
  subst this
  have : x = 2 := by nlinarith
  subst this
  exact hne rfl

/-- Moving in a strictly increasing direction keeps the entries `≥ 2`. -/
lemma G2.mu_of_up {t : Tri} (ht : G2 t) {k : Fin 3} (hk : 0 < delta k t) : G2 (mu k t) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ : 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z := ht
  rcases fin3_cases k with rfl | rfl | rfl <;> simp only [delta_zero, delta_one, delta_two] at hk <;>
    simp only [mu_zero, mu_one, mu_two, G2] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The walk alternating between two directions. -/
def walk (k j : Fin 3) (t : Tri) : ℕ → Tri
  | 0 => t
  | n + 1 => mu (if n % 2 = 0 then k else j) (walk k j t n)

lemma walk_spec {k j : Fin 3} (hkj : k ≠ j) {t : Tri} (ht : G2 t) (hk : 0 < delta k t) :
    ∀ n, G2 (walk k j t n) ∧ 0 < delta (if n % 2 = 0 then k else j) (walk k j t n) := by
  intro n
  induction n with
  | zero => exact ⟨ht, by simpa using hk⟩
  | succ n ih =>
    obtain ⟨hS, hup⟩ := ih
    have hS' : G2 (walk k j t (n + 1)) := hS.mu_of_up hup
    refine ⟨hS', ?_⟩
    have hdown : delta (if n % 2 = 0 then k else j) (walk k j t (n + 1)) < 0 := by
      simp only [walk]; rw [delta_mu]; omega
    refine up_of_down hS' ?_ hdown
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp only [h, this, if_true, one_ne_zero, if_false]; exact hkj
    · have : (n + 1) % 2 = 0 := by omega
      simp only [h, this, if_true, one_ne_zero, if_false]; exact Ne.symm hkj

lemma walk_orbit (k j : Fin 3) (t : Tri) : ∀ n, GammaOrbit t (walk k j t n)
  | 0 => GammaOrbit.refl t
  | n + 1 => (walk_orbit k j t n).step (GammaGen.muStep _ _)

/-- The `Γ̄`-orbit of a triple with entries `≥ 2`, other than `(2, 2, 2)`, is infinite. -/
lemma orbit_infinite {t : Tri} (ht : G2 t) (hne : t ≠ (2, 2, 2)) :
    {t' | GammaOrbit t t'}.Infinite := by
  obtain ⟨k, hk⟩ := exists_up ht hne
  set j : Fin 3 := if k = 0 then 1 else 0 with hj
  have hkj : k ≠ j := by rcases fin3_cases k with rfl | rfl | rfl <;> simp [hj]
  have hmono : StrictMono (fun n => tsum (walk k j t n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have := (walk_spec hkj ht hk n).2
    simp only [walk]; rw [tsum_mu]; omega
  exact Set.infinite_of_injective_forall_mem (f := walk k j t)
    (fun a b hab => hmono.injective (by simp only [hab])) (fun n => walk_orbit k j t n)

lemma orbit_two_two_two {t : Tri} (h : GammaOrbit (2, 2, 2) t) : t = (2, 2, 2) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    cases hs with
    | muStep k => rcases fin3_cases k with rfl | rfl | rfl <;> rfl
    | s12 => rfl
    | s23 => rfl

/-- **BBH Corollary 1.3 (2).** The only finite cluster-cyclic orbit is that of `(2, 2, 2)`: for a
cluster-cyclic triple `(x, y, z) ∈ ℤ³_{≥0}`, the orbit `Γ̄(x, y, z)` is finite iff
`(x, y, z) = (2, 2, 2)` (and then `Γ̄(2, 2, 2) = {(2, 2, 2)}`). -/
theorem bbh_cor_1_3_2 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ¬ MutationAcyclic (cycQ x y z)) :
    {t | GammaOrbit (x, y, z) t}.Finite ↔ (x, y, z) = (2, 2, 2) := by
  have hS := (inST_iff_not_mutationAcyclic hx hy hz).2 h
  constructor
  · intro hfin
    by_contra hne
    exact orbit_infinite hS.ge_two hne hfin
  · intro he
    rw [he]
    refine (Set.finite_singleton ((2, 2, 2) : Tri)).subset fun t ht => ?_
    exact orbit_two_two_two ht

lemma two_u_u_cyclic {u : ℤ} (hu : 2 ≤ u) : ¬ MutationAcyclic (cycQ 2 u u) ∧ markovC 2 u u = 4 :=
  ⟨(inST_iff_not_mutationAcyclic (by norm_num) (by omega) (by omega)).1 (inST_two_u_u hu),
    by unfold markovC; ring⟩

/-- The orbits `Γ̄(2, u, u)`, `u ≥ 2`, are pairwise different. -/
theorem orbit_two_u_u_injective {u v : ℤ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : GammaOrbit (2, u, u) (2, v, v)) : u = v := by
  have hfu : InF (u, u, 2) := (bbh_lemma_5_2c _).2 ⟨u, hu, rfl⟩ |>.1
  have hfv : InF (v, v, 2) := (bbh_lemma_5_2c _).2 ⟨v, hv, rfl⟩ |>.1
  have h1 : GammaOrbit (u, u, 2) (2, u, u) := (isPerm_cyc2 u u 2).gammaOrbit
  have h2 : GammaOrbit (2, v, v) (v, v, 2) := (isPerm_cyc 2 v v).gammaOrbit
  have := inF_unique hfu hfv ((h1.trans h).trans h2)
  simp only [Prod.mk.injEq] at this
  exact this.1

/-- **BBH §1 (after Cor. 1.3) / Cor. 5.3 discussion.** The Markov constant `4` has infinitely many
integral `Γ̄`-orbits: no finite set of triples meets every orbit of `V(4) ∩ ℤ³`. (They contain the
pairwise different cluster-cyclic orbits `Γ̄(2, u, u)`, `u ≥ 2`.) -/
theorem bbh_infinitely_many_orbits_four :
    ¬ ∃ R : Finset Tri, ∀ t : Tri, markovT t = 4 → ∃ r ∈ R, GammaOrbit t r := by
  rintro ⟨R, hR⟩
  have hc : ∀ n : ℕ, ∃ r : R, GammaOrbit (2, (n : ℤ) + 2, (n : ℤ) + 2) r := fun n => by
    obtain ⟨r, hr, ho⟩ := hR (2, (n : ℤ) + 2, (n : ℤ) + 2) (by simp only [markovT_mk]; unfold markovC; ring)
    exact ⟨⟨r, hr⟩, ho⟩
  choose f hf using hc
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have := orbit_two_u_u_injective (by omega) (by omega) ((hf m).trans (he ▸ (hf n).symm))
  omega

end QuiverMutation.BBH
