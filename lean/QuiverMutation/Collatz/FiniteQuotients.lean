import QuiverMutation.Collatz.Presentation

/-!
# Finite quotients cannot see Collatz counterexamples

Milestone C4 of the Collatz formalization (`docs/collatz/journal.md`).

**Theorem** (`finite_quotient_comm`). For every hom `φ : G_C →* F` to a finite group and every integer `n`,
`φ ⁅c, b_n⁆ = 1` (whether or not `n` reaches `1`). More generally (`comm_of_isOfFinOrder`) it suffices
that `φ a` has finite order.

Proof (`comm_all_of_rels`, pure group theory): let `M` be the order of `a`. From `t a t⁻¹ = a²` and
`s a⁶ s⁻¹ = a²` (conjugation preserves orders) `M = M / gcd(M, 2) = M / gcd(M, 6)`, so `gcd(M, 6) = 1`.
The set `R = {r ∈ ℤ | c commutes with b_r}` contains `1`, is `M`-periodic, and is invariant under
`r ↔ 2r` and `2k+1 ↔ 6k+4`; since `M` is odd, also under `x ↔ 3x+1` for all `x`. Writing `u·6 + v·M = 1`
and `z = u (y - 1)`, we get `y ≡ 6z + 1` and `y + 1 ≡ 6z + 2 (mod M)`, and
`6z+1 ↔ 2z ↔ z ↔ 3z+1 ↔ 6z+2`; so `R` is invariant under `y ↦ y + 1`, hence `R = ℤ`.

Consequences: `evalW_collatzWord_eq_one_of_finite` (word form: every assignment of the generators in a
finite group satisfying the seven relators kills `collatzWord n`), and **`not_residuallyFinite`**: the
element `⁅c, b⁆` is nontrivial in `G_C` (`0` never reaches `1`) but dies in every finite quotient.
-/

namespace Collatz

open WordProblem
open scoped commutatorElement

section Abstract

variable {F : Type*} [Group F]

/-- `b_r = a^r b a^{-r}`. -/
def bn (a b : F) (r : ℤ) : F := a ^ r * b * a ^ (-r)

theorem bn_add (a b : F) (p q : ℤ) : bn a b (p + q) = a ^ p * bn a b q * (a ^ p)⁻¹ := by
  simp only [bn, zpow_add, neg_add, zpow_neg]
  group

/-- `Commute c x` and `Commute c y ↔ Commute c (x y x⁻¹)`. -/
theorem commute_conj_iff {c x y : F} (hcx : Commute c x) :
    Commute c (x * y * x⁻¹) ↔ Commute c y := by
  have hc : c = x * c * x⁻¹ := by rw [← hcx.eq, mul_inv_cancel_right]
  conv_lhs => rw [hc]
  exact Commute.conj_iff x

/-- Conjugating powers: if `x a x⁻¹ = a'` then `x a^r x⁻¹ = a'^r`. -/
theorem conj_zpow_of {x a a' : F} (h : x * a = a' * x) (r : ℤ) : x * a ^ r * x⁻¹ = a' ^ r := by
  have h' : x * a * x⁻¹ = a' := by rw [h, mul_inv_cancel_right]
  rw [← h', conj_zpow]

/-- **The group-theoretic core of finite-quotient blindness.** -/
theorem comm_all_of_rels {a b t s c : F} (ha : IsOfFinOrder a)
    (h1 : t * a = a ^ 2 * t) (h2 : t * b = b * t) (h3 : s * a ^ 6 = a ^ 2 * s)
    (h4 : s * bn a b 4 = bn a b 1 * s)
    (h5 : Commute c t) (h6 : Commute c s) (h7 : Commute c (bn a b 1)) (n : ℤ) :
    Commute c (bn a b n) := by
  set R : ℤ → Prop := fun r => Commute c (bn a b r) with hR
  -- conjugation by `t`: `b_r ↦ b_{2r}`
  have ht : ∀ r, t * bn a b r * t⁻¹ = bn a b (2 * r) := by
    intro r
    have e1 := conj_zpow_of h1 r
    have e2 := conj_zpow_of h1 (-r)
    have e3 : t * b * t⁻¹ = b := by rw [h2, mul_inv_cancel_right]
    calc t * bn a b r * t⁻¹ = (t * a ^ r * t⁻¹) * (t * b * t⁻¹) * (t * a ^ (-r) * t⁻¹) := by
          simp only [bn]; group
      _ = bn a b (2 * r) := by
          rw [e1, e2, e3, bn, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
          norm_num
  -- conjugation by `s`: `b_{6k+4} ↦ b_{2k+1}`
  have hs : ∀ k, s * bn a b (6 * k + 4) * s⁻¹ = bn a b (2 * k + 1) := by
    intro k
    have e1 := conj_zpow_of h3 k
    have e2 : s * bn a b 4 * s⁻¹ = bn a b 1 := by rw [h4, mul_inv_cancel_right]
    calc s * bn a b (6 * k + 4) * s⁻¹
        = (s * (a ^ 6) ^ k * s⁻¹) * (s * bn a b 4 * s⁻¹) * (s * (a ^ 6) ^ k * s⁻¹)⁻¹ := by
          rw [bn_add, ← zpow_natCast, ← zpow_mul]
          group
      _ = bn a b (2 * k + 1) := by
          rw [e1, e2, bn_add, ← zpow_natCast, ← zpow_mul]
          norm_num
  have hR2 : ∀ r, R (2 * r) ↔ R r := by
    intro r
    simp only [hR, ← ht r]
    exact commute_conj_iff h5
  have hRodd : ∀ k, R (6 * k + 4) ↔ R (2 * k + 1) := by
    intro k
    simp only [hR, ← hs k]
    exact (commute_conj_iff h6).symm
  -- the order of `a`
  set M := orderOf a with hM
  have hMpos : 0 < M := ha.orderOf_pos
  have hord2 : orderOf (a ^ 2) = M := by
    have e : a ^ 2 = (MulAut.conj t).toMonoidHom a := by
      simp [MulAut.conj_apply, h1]
    rw [e, orderOf_injective _ (MulEquiv.injective _) a]
  have hord6 : orderOf (a ^ 6) = M := by
    have e : a ^ 2 = (MulAut.conj s).toMonoidHom (a ^ 6) := by
      simp [MulAut.conj_apply, h3]
    rw [← hord2, e, orderOf_injective _ (MulEquiv.injective _) (a ^ 6)]
  have hg6 : Nat.gcd M 6 = 1 := by
    have e := orderOf_pow' a (show (6 : ℕ) ≠ 0 by norm_num)
    rw [hord6, ← hM] at e
    rcases Nat.div_eq_self.1 e.symm with h | h
    · omega
    · exact h
  have hodd : M % 2 = 1 := by
    have : Nat.Coprime M 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hg6
    exact Nat.odd_iff.1 (Nat.coprime_two_right.1 this)
  -- periodicity
  have haM : a ^ (M : ℤ) = 1 := by rw [zpow_natCast, hM, pow_orderOf_eq_one]
  have hper : ∀ r j : ℤ, R (r + M * j) ↔ R r := by
    intro r j
    have e : bn a b (r + M * j) = bn a b r := by
      have hj : a ^ ((M : ℤ) * j) = 1 := by rw [zpow_mul, haM, one_zpow]
      simp only [bn, zpow_add, neg_add, hj, mul_one, zpow_neg, inv_one]
    simp only [hR, e]
  -- `x ↔ 3x + 1` for all `x`
  have h3x : ∀ x, R (3 * x + 1) ↔ R x := by
    intro x
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have h := hRodd ((x + M) / 2)
      rw [show 6 * ((x + M) / 2) + 4 = (3 * x + 1) + M * 3 by omega,
        show 2 * ((x + M) / 2) + 1 = x + M * 1 by omega, hper, hper] at h
      exact h
    · have h := hRodd (x / 2)
      rw [show 6 * (x / 2) + 4 = 3 * x + 1 by omega, show 2 * (x / 2) + 1 = x by omega] at h
      exact h
  -- Bézout
  obtain ⟨u, v, huv⟩ : IsCoprime (6 : ℤ) (M : ℤ) := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime, Nat.Coprime,
      Nat.gcd_comm]
    exact hg6
  have hstep : ∀ y, R (y + 1) ↔ R y := by
    intro y
    set z := u * (y - 1)
    have e1 : 6 * z + 1 = y + M * (-(v * (y - 1))) := by linear_combination (y - 1) * huv
    have e2 : 6 * z + 2 = (y + 1) + M * (-(v * (y - 1))) := by linear_combination (y - 1) * huv
    rw [← hper (y + 1) (-(v * (y - 1))), ← e2, ← hper y (-(v * (y - 1))), ← e1,
      show 6 * z + 2 = 2 * (3 * z + 1) by ring, show 6 * z + 1 = 3 * (2 * z) + 1 by ring,
      hR2, h3x, h3x, hR2]
  -- conclusion
  have h0 : R 0 := (hstep 0).1 (by simpa using h7)
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact (hstep i).2 ih
  | pred i ih => exact (hstep (-(i : ℤ) - 1)).1 (by simpa using ih)

end Abstract

/-! ### The presented group -/

/-- The seven relations among the generators of `G_C`. -/
theorem pg_rels' :
    pg gt * pg ga = pg ga ^ 2 * pg gt ∧
    pg gt * pg gb = pg gb * pg gt ∧
    pg gs * pg ga ^ 6 = pg ga ^ 2 * pg gs ∧
    pg gs * bn (pg ga) (pg gb) 4 = bn (pg ga) (pg gb) 1 * pg gs ∧
    Commute (pg gc) (pg gt) ∧
    Commute (pg gc) (pg gs) ∧
    Commute (pg gc) (bn (pg ga) (pg gb) 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := pg_rels
  have hfb : ∀ n : ℤ, fB (bb n) = bn (pg ga) (pg gb) n := by
    intro n
    rw [bb_eq, map_mul, map_mul, map_zpow, map_zpow, fB_A, fB_B0, bn]
  have hfA : ∀ n : ℤ, fB (A ^ n) = pg ga ^ n := fun n => by rw [map_zpow, fB_A]
  rw [hfA, hfA] at h1 h3
  rw [fB_B0] at h2
  rw [hfb, hfb] at h4
  rw [hfb] at h7
  exact ⟨by simpa using h1, h2, by simpa using h3, h4, h5, h6, h7⟩

theorem bn_pg (n : ℤ) : bn (pg ga) (pg gb) n = bP n := rfl

/-- **Finite-quotient blindness, general form**: for every hom `φ` out of `G_C` such that `φ a` has
finite order, `φ ⁅c, b_n⁆ = 1` for every integer `n`. -/
theorem comm_of_isOfFinOrder {F : Type*} [Group F] (φ : CollatzGroup →* F)
    (ha : IsOfFinOrder (φ (pg ga))) (n : ℤ) : φ ⁅pg gc, bP n⁆ = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := pg_rels'
  have hbn : ∀ r, φ (bn (pg ga) (pg gb) r) = bn (φ (pg ga)) (φ (pg gb)) r := by
    intro r; simp only [bn, map_mul, map_zpow]
  have key := comm_all_of_rels ha
    (by simpa using congrArg φ h1) (by simpa using congrArg φ h2)
    (by simpa using congrArg φ h3) (by simpa [hbn] using congrArg φ h4)
    (h5.map φ) (h6.map φ) (by simpa [hbn] using h7.map φ) n
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, ← bn_pg, hbn]
  exact key

/-- **Finite-quotient blindness**: for every hom `φ : G_C →* F` to a finite group and every integer `n`,
`φ ⁅c, a^n b a^{-n}⁆ = 1`. -/
theorem finite_quotient_comm {F : Type*} [Group F] [Finite F] (φ : CollatzGroup →* F) (n : ℤ) :
    φ ⁅pg gc, bP n⁆ = 1 :=
  comm_of_isOfFinOrder φ (isOfFinOrder_of_finite _) n

/-- The same for the word `collatzWord n`. -/
theorem finite_quotient_collatzWord {F : Type*} [Group F] [Finite F] (φ : CollatzGroup →* F)
    (n : ℕ) : φ (PresentedGroup.mk (relSet collatzRels) (FreeGroup.mk (collatzWord n))) = 1 := by
  rw [mk_collatzWord]
  exact finite_quotient_comm φ n

/-- **Word form**: every assignment of the five generators in a finite group satisfying the seven
relators sends `collatzWord n = [c, aⁿ b a⁻ⁿ]` to `1`. -/
theorem evalW_collatzWord_eq_one_of_finite {F : Type*} [Group F] [Finite F] (g : Fin 5 → F)
    (hg : ∀ r ∈ collatzRels, evalW g r = 1) (n : ℕ) : evalW g (collatzWord n) = 1 := by
  have hrel : ∀ r ∈ relSet collatzRels, FreeGroup.lift g r = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [lift_mk_eq_evalW]
    exact hg w hw
  have h := finite_quotient_collatzWord (PresentedGroup.toGroup hrel) n
  rwa [toGroup_mk] at h

/-- **`G_C` is not residually finite**: `⁅c, b⁆ ≠ 1`, but it dies in every finite quotient. -/
theorem not_residuallyFinite :
    ∃ x : CollatzGroup, x ≠ 1 ∧ ∀ (F : Type) [Group F] [Finite F] (φ : CollatzGroup →* F), φ x = 1 :=
  ⟨⁅pg gc, bP 0⁆, fun h => zero_not_mem_compOne ((comm_bP_eq_one_iff 0).1 h),
    fun _ _ _ φ => finite_quotient_comm φ 0⟩

end Collatz

/-
Axiom check (`lean/scratch-CZ/Axioms1.lean`, 2026-11-30): `finite_quotient_comm`,
`evalW_collatzWord_eq_one_of_finite`, `not_residuallyFinite` depend on [propext, Classical.choice, Quot.sound].
-/
