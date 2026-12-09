import QuiverMutation.Skew.ST.CanMutateS
import QuiverMutation.ST.OnlyIf

/-!
# The "only if" half of [ST, Thm 1.4] for skew-symmetrizable `B⁰` (species port of `ST/OnlyIf.lean`)

* `cvec_mutate_eq_cmutS`: by Nakanishi–Zelevinsky for skew-symmetrizable matrices
  (`exchange_eq_cT_mul_mul_cS`: `D B_t = C_tᵀ (D B⁰) C_t`) and sign-coherence, seed mutation acts on
  `c`-vectors by `cmutS`.
* `exists_noncrossing_of_seedS`: for a species realizing `(d, B⁰)`, every seed `seedOf B0 ks` has a noncrossing
  family whose classes are its `c`-vectors, are real roots, and have `dim End = d` termwise.
* **`speyerThomasS_onlyIf`**: the forward implication of `SpeyerThomasS d B⁰`.
-/

namespace QuiverMutation.Skew

open Matrix
open QuiverMutation.ST (cvec_mutate_ne cvec_mutate_self C_eq_colMat_cvec transpose_colMat_mul_mul_apply
  seedOf_append_singleton)

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

/-- Entries of `D B_t`: `d_a b^t_{ab} = ω(c_a, c_b)` with `ω = D B⁰`. -/
lemma om_seed_apply (h : SignCohSym.IsSymz d B0) (ks : List (Fin n)) (a b : Fin n) :
    d a * (seedOf B0 ks).B a b =
      bil (SignCohSym.Om d B0) ((seedOf B0 ks).cvec a) ((seedOf B0 ks).cvec b) := by
  have e := congrFun (congrFun (exchange_eq_cT_mul_mul_cS h ks) a) b
  rw [SignCohSym.Om_apply, C_eq_colMat_cvec] at e
  exact e.trans (transpose_colMat_mul_mul_apply (SignCohSym.Om d B0) (seedOf B0 ks).cvec a b)

/-- **Seed mutation acts on `c`-vectors by `cmutS`** (skew-symmetrizable `B⁰`, sign-coherent `c`-vectors). -/
theorem cvec_mutate_eq_cmutS (h : SignCohSym.IsSymz d B0) (ks : List (Fin n))
    (hsign : ∀ a, Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a)) (i : Fin n) :
    ((seedOf B0 ks).mutate i).cvec = cmutS d B0 i (seedOf B0 ks).cvec := by
  funext j
  simp only [cmutS]
  by_cases hji : j = i
  · subst hji; rw [if_pos rfl, cvec_mutate_self]
  rw [if_neg hji]
  have hb : (seedOf B0 ks).B i j =
      bil (SignCohSym.Om d B0) ((seedOf B0 ks).cvec i) ((seedOf B0 ks).cvec j) / d i := by
    rw [← om_seed_apply h ks i j, Int.mul_ediv_cancel_left _ (h.pos i).ne']
  by_cases hn : Nonneg ((seedOf B0 ks).cvec i)
  · rw [if_pos hn, one_mul, ← hb, (cvec_mutate_ne hji).1 hn]
  · rw [if_neg hn, neg_one_mul, ← hb, (cvec_mutate_ne hji).2 ((hsign i).resolve_left hn)]

section Induction

variable {k : Type} [Field k] {S : SpeciesS k n}

/-- **[ST, Thm 7.2(1)] along a path, species form**: for every mutation sequence `ks` there is a noncrossing
family whose classes are the `c`-vectors of `seedOf B0 ks`, are real roots, and satisfy `dim End = d`. -/
theorem exists_noncrossing_of_seedS (hR : RealS S d B0) (ks : List (Fin n)) :
    ∃ V : Fin n → SRepS S, IsNoncrossingS V ∧ (∀ a, IsRealRoot (cartan B0) (V a).cls) ∧
      (∀ a, (homDimS (V a).X (V a).X : ℤ) = d a) ∧
      ∀ a, (seedOf B0 ks).cvec a = (V a).cls := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨baseNC, isNoncrossing_baseNC hR, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · rw [baseNC_cls]; exact IsRealRoot.simple a
    · rw [baseNC_X, homDimS_simple, if_pos rfl]; exact hR.2.2.1 a
    · rw [baseNC_cls]; ext r
      simp [Seed.cvec, simple, Pi.single_apply, Matrix.one_apply, eq_comm]
  | append_singleton ks i ih =>
    obtain ⟨V, hV, hroot, hd, hc⟩ := ih
    have hsign : ∀ a, Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a) := fun a => by
      rw [hc a]; exact (V a).cls_nonneg_or_nonpos
    refine ⟨ncMut V i, hV.ncMut i, hV.isRealRoot_ncMut hR hroot i, fun a => ?_, fun a => ?_⟩
    · rw [hV.homDimS_ncMut hR i a]; exact hd a
    · have hcv : (seedOf B0 ks).cvec = fun a => (V a).cls := funext hc
      rw [seedOf_append_singleton, cvec_mutate_eq_cmutS hR.1 ks hsign i, hcv,
        ← hV.cls_ncMut hR hd i]

end Induction

/-- **The "only if" half of Speyer–Thomas, Theorem 1.4, for skew-symmetrizable `B⁰`**: the forward
implication of `SpeyerThomasS d B⁰` (proved with the species of `exists_realizing`). -/
theorem speyerThomasS_onlyIf (h : SignCohSym.IsSymz d B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) →
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProdS d B0 (v ∘ τ) = coxeter B0)) := by
  rintro ⟨ks, ℓ, hv⟩
  obtain ⟨S, hS⟩ := exists_realizing h
  have hR : RealS S d B0 := ⟨h, hup, hS⟩
  obtain ⟨V, hV, hroot, -, hc⟩ := exists_noncrossing_of_seedS hR ks
  have hv' : v = fun a => ((V ∘ ℓ) a).cls := funext fun a => by rw [← hv a, hc]; rfl
  subst hv'
  exact (hV.comp_perm ℓ).conditions hR fun a => hroot (ℓ a)

/-- **Sign-coherence of `c`-vectors** for skew-symmetrizable `B⁰` (via noncrossing families). -/
theorem cvec_signCoherentS (h : SignCohSym.IsSymz d B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) :
    Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a) := by
  obtain ⟨S, hS⟩ := exists_realizing h
  obtain ⟨V, -, -, -, hc⟩ := exists_noncrossing_of_seedS (S := S) ⟨h, hup, hS⟩ ks
  rw [hc a]; exact (V a).cls_nonneg_or_nonpos

end QuiverMutation.Skew
