import Mathlib

/-!
# Kac's theorem, S3a: the algebraic closure of `F_p`, Frobenius, finite subfields

`Ω p = \bar F_p` (`AlgebraicClosure (ZMod p)`), `frob p r : Ω ≃+* Ω`, `x ↦ x^{p^r}`, and
`Fq p r = {x | x^{p^r} = x}` (a subfield with `p^r` elements for `r ≠ 0`).
`exists_mem_Fq` (Lemma A of KAC-PROOF.md): every element of `Ω` lies in some `Fq p r`.
-/

namespace QuiverMutation.KacThm

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- `\bar F_p`. -/
abbrev Ω := AlgebraicClosure (ZMod p)

/-- The Frobenius `x ↦ x^{p^r}` of `Ω` as a ring automorphism. -/
noncomputable abbrev frob (r : ℕ) : Ω p ≃+* Ω p := iterateFrobeniusEquiv (Ω p) p r

lemma frob_apply (r : ℕ) (x : Ω p) : frob p r x = x ^ p ^ r := rfl

lemma frob_add (r s : ℕ) (x : Ω p) : frob p (r + s) x = frob p r (frob p s x) := by
  simp only [frob_apply, ← pow_mul, ← pow_add]; ring_nf

lemma frob_zero (x : Ω p) : frob p 0 x = x := by simp [frob_apply]

/-- The fixed field of `frob p r`: `F_{p^r}` (for `r ≠ 0`). -/
noncomputable def Fq (r : ℕ) : Subfield (Ω p) :=
  RingHom.eqLocusField (iterateFrobenius (Ω p) p r) (RingHom.id (Ω p))

lemma mem_Fq {r : ℕ} {x : Ω p} : x ∈ Fq p r ↔ x ^ p ^ r = x := Iff.rfl

lemma mem_Fq_iff_frob {r : ℕ} {x : Ω p} : x ∈ Fq p r ↔ frob p r x = x := Iff.rfl

lemma frob_pow_mem {r : ℕ} {x : Ω p} (hx : x ∈ Fq p r) (s : ℕ) : x ^ p ^ (r * s) = x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih]; exact hx

lemma Fq_mono {r m : ℕ} (h : r ∣ m) : Fq p r ≤ Fq p m := by
  obtain ⟨s, rfl⟩ := h
  intro x hx
  exact frob_pow_mem p hx s

lemma frob_mem_Fq {r m : ℕ} {x : Ω p} (hx : x ∈ Fq p m) : frob p r x ∈ Fq p m := by
  rw [mem_Fq_iff_frob] at hx ⊢
  rw [← frob_add, add_comm, frob_add, hx]

/-- The polynomial `X^{p^r} − X` over `F_p`. -/
noncomputable abbrev galPoly (r : ℕ) : (ZMod p)[X] := X ^ p ^ r - X

lemma galPoly_ne_zero {r : ℕ} (hr : r ≠ 0) : galPoly p r ≠ 0 :=
  FiniteField.X_pow_card_pow_sub_X_ne_zero _ hr hp.out.one_lt

lemma mem_Fq_iff_rootSet {r : ℕ} (hr : r ≠ 0) (x : Ω p) :
    x ∈ Fq p r ↔ x ∈ (galPoly p r).rootSet (Ω p) := by
  rw [mem_rootSet_of_ne (galPoly_ne_zero p hr), mem_Fq]
  simp [sub_eq_zero]

lemma Fq_eq_rootSet {r : ℕ} (hr : r ≠ 0) :
    ((Fq p r : Subfield (Ω p)) : Set (Ω p)) = (galPoly p r).rootSet (Ω p) :=
  Set.ext fun x => mem_Fq_iff_rootSet p hr x

instance (r : ℕ) [NeZero r] : Finite (Fq p r) := by
  have : ((Fq p r : Subfield (Ω p)) : Set (Ω p)).Finite := by
    rw [Fq_eq_rootSet p (NeZero.ne r)]
    exact (galPoly p r).rootSet_finite (Ω p)
  exact this.to_subtype

noncomputable instance (r : ℕ) [NeZero r] : Fintype (Fq p r) := Fintype.ofFinite _

/-- `|F_{p^r}| = p^r`. -/
theorem card_Fq {r : ℕ} (hr : r ≠ 0) : Nat.card (Fq p r) = p ^ r := by
  classical
  have hsep : (galPoly p r).Separable := galois_poly_separable p _ (dvd_pow (dvd_refl p) hr)
  have key := card_rootSet_eq_natDegree (K := Ω p) hsep (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hr hp.out.one_lt] at key
  rw [← key, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.setCongr (Fq_eq_rootSet p hr))

/-- **Lemma A**: every element of `\bar F_p` lies in a finite subfield `F_{p^r}`. -/
theorem exists_mem_Fq (x : Ω p) : ∃ r, r ≠ 0 ∧ x ∈ Fq p r := by
  classical
  have hint : IsIntegral (ZMod p) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {x}) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) {x}) := Fintype.ofFinite _
  set K := IntermediateField.adjoin (ZMod p) {x}
  set m := Module.finrank (ZMod p) K
  have hcard : Fintype.card K = p ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hm : m ≠ 0 := Module.finrank_pos.ne'
  refine ⟨m, hm, ?_⟩
  have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩ : K)
  rw [hcard] at h
  have := congrArg Subtype.val h
  simpa using this

/-- Finitely many elements lie in a common finite subfield. -/
theorem exists_mem_Fq_finset (s : Finset (Ω p)) : ∃ r, r ≠ 0 ∧ ∀ x ∈ s, x ∈ Fq p r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    obtain ⟨r, hr, hs⟩ := ih
    obtain ⟨r', hr', ha⟩ := exists_mem_Fq p a
    refine ⟨r * r', mul_ne_zero hr hr', ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Fq_mono p (dvd_mul_left r' r) ha
    · exact Fq_mono p (dvd_mul_right r r') (hs x hx)

end QuiverMutation.KacThm
