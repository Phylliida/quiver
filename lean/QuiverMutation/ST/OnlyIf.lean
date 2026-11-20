import QuiverMutation.ST.CanMutate

/-!
# The "only if" half of [ST, Thm 1.4] (milestone M7)

[ST, Thm 7.1/7.2(1), §8]; [RS3, L 3.27, 3.28]; BLUEPRINT §2.4(C), (D), §5 M7.

* **Seed side.** `cvec_mutate_ne`, `cvec_mutate_self` (copied from `SeedOrder.lean`, whose import
  closure contains `Axioms.Literature`): the `c`-vector mutation rule. `C_eq_colMat_cvec` and
  `transpose_mul_mul_apply_eq_dotProduct`: the entries of `Cᵀ B⁰ C` are `c_a ⬝ᵥ (B⁰ *ᵥ c_b)`.
* **`cvec_mutate_eq_cmut`** ([RS3, L 3.28] in computed form): if `B = Cᵀ B⁰ C` and the `c`-vectors
  are sign-coherent, seed mutation acts on `c`-vectors by `cmut` (M6).
* **`exists_noncrossing_of_seed`** ([ST, Thm 7.2(1)] along a path, BLUEPRINT §2.4(D)): every seed
  `seedOf B0 ks` has a noncrossing family `V` (over any field) whose classes are its `c`-vectors
  and are real roots, and `B = Cᵀ B⁰ C` holds there. Induction on `ks`: the base is `baseNC`, the
  step is `ncMut` (M6), the `B`-identity is the Nakanishi–Zelevinsky algebra of `NZ.lean`
  (`mutate_eq_transpose_mul_mul`, `mutate_C_eq_mul`), with sign-coherence supplied by the classes.
* **`speyerThomas_onlyIf`**: the forward implication of the axiom `speyerThomas`, verbatim, proved
  with `k := ℚ` from `IsNoncrossing.conditions` (M5).
* Axiom-free replacements for `NZ.lean`: `cvec_signCoherent'` and `exchange_eq_cT_mul_mul_c'`
  (same statements as `cvec_signCoherent` and `exchange_eq_cT_mul_mul_c`).
* Exports for M10: `IsNoncrossing.seed_mutate` (one step of the induction), `cvec_seedOf_append`
  (`c`-vectors of `seedOf B0 (ks ++ [i])` are `cmut B0 i` of those of `seedOf B0 ks`) and
  `cmut_comp_perm` (relabelling).

**Name clash** (as in `CanMutate`): inside a declaration named `IsNoncrossing.*`, write
`ST.ncMut V i` for the function.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

/-! ### The seed-side mutation rule (copied from `SeedOrder.lean`) -/

/-- `c`-vectors under mutation: `c'_k = -c_k`, and `c'_j = c_j + [ε b_kj]₊ c_k` for `j ≠ k`,
where `ε` is the sign of `c_k`. (Verbatim copy of `QuiverMutation.cvec_mutate_ne`.) -/
lemma cvec_mutate_ne {t : Seed n} {k j : Fin n} (hjk : j ≠ k) :
    (Nonneg (t.cvec k) → (t.mutate k).cvec j = t.cvec j + pos (t.B k j) • t.cvec k) ∧
    (Nonpos (t.cvec k) → (t.mutate k).cvec j = t.cvec j + pos (-t.B k j) • t.cvec k) := by
  constructor
  · intro h; ext i
    have hi := h i
    simp only [Seed.cvec, Seed.mutate, if_neg hjk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Seed.cvec] at hi
    rw [show pos (t.C i k) = t.C i k from max_eq_left hi,
      show pos (-t.C i k) = 0 from max_eq_right (by linarith)]
    ring
  · intro h; ext i
    have hi := h i
    simp only [Seed.cvec, Seed.mutate, if_neg hjk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Seed.cvec] at hi
    rw [show pos (t.C i k) = 0 from max_eq_right hi,
      show pos (-t.C i k) = -t.C i k from max_eq_left (by linarith)]
    ring

/-- (Verbatim copy of `QuiverMutation.cvec_mutate_self`.) -/
lemma cvec_mutate_self {t : Seed n} {k : Fin n} : (t.mutate k).cvec k = -t.cvec k := by
  ext i; simp [Seed.cvec, Seed.mutate]

/-- The `C`-matrix is the column matrix of the `c`-vectors. -/
lemma C_eq_colMat_cvec (t : Seed n) : t.C = colMat t.cvec := by
  ext i a; rfl

/-- Entries of `Cᵀ B⁰ C`: `(Cᵀ B⁰ C)_{ab} = c_a ⬝ᵥ (B⁰ *ᵥ c_b)` (the form used by `cmut`). -/
lemma transpose_mul_mul_apply_eq_dotProduct (t : Seed n) (B0 : Mat n) (a b : Fin n) :
    (t.Cᵀ * B0 * t.C) a b = t.cvec a ⬝ᵥ (B0 *ᵥ t.cvec b) := by
  rw [C_eq_colMat_cvec, transpose_colMat_mul_mul_apply]; rfl

/-! ### Seed mutation acts on `c`-vectors by `cmut` -/

/-- **[RS3, L 3.28] in computed form**: if `B = Cᵀ B⁰ C` and the `c`-vectors are sign-coherent,
then mutation at `i` acts on the `c`-vectors by the class-level rule `cmut` of M6. (When `c_i = 0`
both branches agree, so no nonvanishing hypothesis is needed.) -/
theorem cvec_mutate_eq_cmut {B0 : Mat n} {t : Seed n} (hB : t.B = t.Cᵀ * B0 * t.C)
    (hsign : ∀ a, Nonneg (t.cvec a) ∨ Nonpos (t.cvec a)) (i : Fin n) :
    (t.mutate i).cvec = cmut B0 i t.cvec := by
  funext j
  simp only [cmut]
  by_cases hji : j = i
  · subst hji; rw [if_pos rfl, cvec_mutate_self]
  rw [if_neg hji]
  have hb : t.B i j = t.cvec i ⬝ᵥ (B0 *ᵥ t.cvec j) := by
    rw [hB, transpose_mul_mul_apply_eq_dotProduct]
  by_cases hn : Nonneg (t.cvec i)
  · rw [if_pos hn, one_mul, ← hb, (cvec_mutate_ne hji).1 hn]
  · rw [if_neg hn, neg_one_mul, ← hb,
      (cvec_mutate_ne hji).2 ((hsign i).resolve_left hn)]

/-! ### Every seed comes from a noncrossing family (BLUEPRINT §2.4(D)) -/

section Induction

variable {k : Type} [Field k] {B0 : Mat n}

/-- The induction step of `exists_noncrossing_of_seed` at the level of one seed: if `V` is
noncrossing with real-root classes equal to the `c`-vectors of `t`, and `B = Cᵀ B⁰ C` holds at
`t`, then the same holds at `t.mutate i` with the family `ncMut V i`. -/
theorem IsNoncrossing.seed_mutate (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {V : Fin n → SRep k B0} (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    {t : Seed n} (htB : IsSkew t.B) (hB : t.B = t.Cᵀ * B0 * t.C) (hc : ∀ a, t.cvec a = (V a).cls)
    (i : Fin n) :
    IsNoncrossing (ST.ncMut V i) ∧ (∀ a, IsRealRoot (cartan B0) (ST.ncMut V i a).cls) ∧
      (t.mutate i).B = (t.mutate i).Cᵀ * B0 * (t.mutate i).C ∧
      ∀ a, (t.mutate i).cvec a = (ST.ncMut V i a).cls := by
  have hsign : ∀ a, Nonneg (t.cvec a) ∨ Nonpos (t.cvec a) := fun a => by
    rw [hc a]; exact (V a).cls_nonneg_or_nonpos
  refine ⟨hV.ncMut i, hV.isRealRoot_ncMut hskew hup hroot i, ?_, fun a => ?_⟩
  · -- `B = Cᵀ B⁰ C` propagates (the algebra of `NZ.exchange_eq_cT_mul_mul_c`)
    obtain ⟨s, hs, hsg⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ r, 0 ≤ s * t.C r i := by
      rcases hsign i with h | h
      · exact ⟨1, Or.inl rfl, fun r => by simpa using h r⟩
      · exact ⟨-1, Or.inr rfl, fun r => by simpa using h r⟩
    change mutate i t.B = (t.mutate i).Cᵀ * B0 * (t.mutate i).C
    rw [mutate_eq_transpose_mul_mul htB i hs, mutate_C_eq_mul t i hs hsg, hB, transpose_mul]
    simp only [Matrix.mul_assoc]
  · have hcv : t.cvec = fun a => (V a).cls := funext hc
    rw [cvec_mutate_eq_cmut hB hsign i, hcv, ← hV.cls_ncMut hskew hup i]

/-- **[ST, Thm 7.2(1)] along a path** (BLUEPRINT §2.4(D)): for every mutation sequence `ks` there
is a noncrossing family over `k` whose classes are the `c`-vectors of `seedOf B0 ks` and are real
roots; moreover `B = Cᵀ B⁰ C` at that seed. -/
theorem exists_noncrossing_of_seed (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    ∃ V : Fin n → SRep k B0, IsNoncrossing V ∧ (∀ a, IsRealRoot (cartan B0) (V a).cls) ∧
      (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C ∧
      ∀ a, (seedOf B0 ks).cvec a = (V a).cls := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨baseNC, isNoncrossing_baseNC hskew hup, fun a => ?_, by simp, fun a => ?_⟩
    · rw [baseNC_cls]; exact IsRealRoot.simple a
    · rw [baseNC_cls]; ext r
      simp [Seed.cvec, simple, Pi.single_apply, Matrix.one_apply, eq_comm]
  | append_singleton ks i ih =>
    obtain ⟨V, hV, hroot, hB, hc⟩ := ih
    have htB : IsSkew (seedOf B0 ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
    rw [seedOf_append_singleton]
    exact ⟨ncMut V i, hV.seed_mutate hskew hup hroot htB hB hc i⟩

end Induction

/-! ### Main theorems -/

/-- **The "only if" half of Speyer–Thomas, Theorem 1.4**: the forward implication of the axiom
`speyerThomas` (`Axioms/Literature.lean`), with the same statement. -/
theorem speyerThomas_onlyIf {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) →
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)) := by
  rintro ⟨ks, ℓ, h⟩
  obtain ⟨V, hV, hroot, -, hc⟩ := exists_noncrossing_of_seed (k := ℚ) hskew hup ks
  have hv : v = fun a => ((V ∘ ℓ) a).cls := funext fun a => by rw [← h a, hc]; rfl
  subst hv
  exact (hV.comp_perm ℓ).conditions hskew hup fun a => hroot (ℓ a)

/-- **Sign-coherence of `c`-vectors**, axiom-free (same statement as `NZ.cvec_signCoherent`). -/
theorem cvec_signCoherent' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) :
    Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a) := by
  obtain ⟨V, -, -, -, hc⟩ := exists_noncrossing_of_seed (k := ℚ) hskew hup ks
  rw [hc a]; exact (V a).cls_nonneg_or_nonpos

/-- **Writeup Theorem 2.2(b)**, axiom-free: `B^t = C_tᵀ B⁰ C_t` (same statement as
`NZ.exchange_eq_cT_mul_mul_c`). -/
theorem exchange_eq_cT_mul_mul_c' (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C :=
  (exists_noncrossing_of_seed (k := ℚ) hskew hup ks).choose_spec.2.2.1

/-! ### Exports for M10 (reachability calculus) -/

/-- Along any mutation sequence, one more mutation acts on the `c`-vectors by `cmut`. -/
theorem cvec_seedOf_append {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (i : Fin n) :
    (seedOf B0 (ks ++ [i])).cvec = cmut B0 i (seedOf B0 ks).cvec := by
  rw [seedOf_append_singleton]
  exact cvec_mutate_eq_cmut (exchange_eq_cT_mul_mul_c' B0 hskew hup ks)
    (cvec_signCoherent' hskew hup ks) i

/-- `cmut` is equivariant under relabelling the family. -/
lemma cmut_comp_perm (B0 : Mat n) (ℓ : Equiv.Perm (Fin n)) (i : Fin n) (c : Fin n → Vec n) :
    cmut B0 (ℓ i) c ∘ ℓ = cmut B0 i (c ∘ ℓ) := by
  funext j; simp [cmut, ℓ.injective.eq_iff]

end QuiverMutation.ST
