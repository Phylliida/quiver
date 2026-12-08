import QuiverMutation.Kac.MatRep

/-!
# Kac's theorem, S3e: operations on isomorphism classes

* `RepCl.add`: direct sum of classes; `RepCl.dec_add`, `RepCl.dec_mk_sumList` (Krull–Schmidt multisets).
* `msum`: block-diagonal sum of matrix representations, `ofM (msum M N) ≅ ofM M ⊕ ofM N`.
* `RepCl.map f`: base change of classes along a field homomorphism `f` (via matrix forms), with `map_mk`,
  `map_add`, `dim_map`; for automorphisms `indec_map_aut`.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

variable {n : ℕ} {B0 : Mat n} {k : Type} [Field k]

/-! ### Direct sums of classes -/

/-- Direct sum of classes. -/
noncomputable def RepCl.add (c c' : RepCl k B0) : RepCl k B0 :=
  RepCl.mk ((Quotient.out c).sum (Quotient.out c'))

lemma RepCl.mk_sum (V W : Rep k B0) : RepCl.mk (V.sum W) = (RepCl.mk V).add (RepCl.mk W) := by
  apply RepCl.mk_eq_iff.2
  exact ⟨RepIso.sumCongr (RepCl.out_mk V).some.symm (RepCl.out_mk W).some.symm⟩

/-- The zero class. -/
noncomputable def RepCl.zero : RepCl k B0 := RepCl.mk (zeroRep k B0)

lemma RepCl.dec_mk_sumList {L : List (Rep k B0)} (hL : ∀ X ∈ L, IsIndec X) :
    (RepCl.mk (sumList L)).dec = ((L.map RepCl.mk : List (RepCl k B0)) : Multiset (RepCl k B0)) :=
  decCl_eq_of_sumList hL (RepIso.refl _)

lemma RepCl.dec_zero : (RepCl.zero : RepCl k B0).dec = 0 := by
  have := RepCl.dec_mk_sumList (k := k) (B0 := B0) (L := []) (by simp)
  simpa using this

lemma RepCl.dec_add (c c' : RepCl k B0) : (c.add c').dec = c.dec + c'.dec := by
  induction c using Quotient.inductionOn with
  | h V =>
  induction c' using Quotient.inductionOn with
  | h W =>
  change (RepCl.add (RepCl.mk V) (RepCl.mk W)).dec = (RepCl.mk V).dec + (RepCl.mk W).dec
  rw [← RepCl.mk_sum]
  obtain ⟨φV⟩ := decomp_iso V
  obtain ⟨φW⟩ := decomp_iso W
  have hiso : RepIso (V.sum W) (sumList (decomp V ++ decomp W)) :=
    (RepIso.sumCongr φV φW).trans (sumList_append _ _).symm
  have hL : ∀ X ∈ decomp V ++ decomp W, IsIndec X := by
    intro X hX
    rcases List.mem_append.1 hX with h | h
    · exact decomp_indec V X h
    · exact decomp_indec W X h
  change decCl (V.sum W) = decCl V + decCl W
  rw [decCl_eq_of_sumList hL hiso]
  simp [decCl, List.map_append]

lemma RepCl.dim_add (c c' : RepCl k B0) : (c.add c').dim = c.dim + c'.dim := by
  change dimN ((Quotient.out c).sum (Quotient.out c')) = _
  rw [dimN_sum]
  conv_rhs => rw [← RepCl.mk_out c, ← RepCl.mk_out c']
  rfl

lemma RepCl.eq_zero_of_dec {c : RepCl k B0} (h : c.dec = 0) : c = RepCl.zero := by
  rw [← RepCl.ofMs_dec c, h, ← RepCl.ofMs_dec RepCl.zero, RepCl.dec_zero]

lemma RepCl.dim_eq_zero_iff_dec {c : RepCl k B0} : c.dim = 0 ↔ c.dec = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hle : x.dim ≤ (c.dec.map RepCl.dim).sum := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx)
    rw [← RepCl.dim_eq_sum, h] at hle
    exact (c.dec_indec x hx).dim_ne_zero (le_antisymm hle (zero_le _))
  · intro h
    rw [RepCl.dim_eq_sum, h]; simp

/-! ### Block sums of matrix representations -/

section MSum

variable {α β : Fin n → ℕ}

/-- Block-diagonal sum of matrix representations. -/
def msum (M : MR k B0 α) (N : MR k B0 β) : MR k B0 (α + β) := fun p =>
  (Matrix.fromBlocks (M p) 0 0 (N p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The vertex isomorphism `k^{a+b} ≅ k^a × k^b`. -/
def splitE (a b : ℕ) : (Fin (a + b) → k) ≃ₗ[k] (Fin a → k) × (Fin b → k) :=
  (LinearEquiv.funCongrLeft k k finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ k k)

lemma splitE_apply (a b : ℕ) (v : Fin (a + b) → k) :
    splitE a b v = (v ∘ finSumFinEquiv ∘ Sum.inl, v ∘ finSumFinEquiv ∘ Sum.inr) := rfl

/-- `ofM (msum M N) ≅ ofM M ⊕ ofM N`. -/
def msumIso (M : MR k B0 α) (N : MR k B0 β) : RepIso (ofM (msum M N)) ((ofM M).sum (ofM N)) where
  e i := splitE (α i) (β i)
  comm i j a v := by
    change (M ⟨i, j, a⟩ *ᵥ (v ∘ finSumFinEquiv ∘ Sum.inl), N ⟨i, j, a⟩ *ᵥ (v ∘ finSumFinEquiv ∘ Sum.inr)) =
      ((msum M N ⟨i, j, a⟩ *ᵥ v) ∘ finSumFinEquiv ∘ Sum.inl,
        (msum M N ⟨i, j, a⟩ *ᵥ v) ∘ finSumFinEquiv ∘ Sum.inr)
    simp only [msum]
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Equiv.symm_symm, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    refine Prod.ext ?_ ?_ <;> funext x <;> simp [Function.comp_def]

lemma MR.map_msum {L : Type} [Field L] (f : k →+* L) (M : MR k B0 α) (N : MR k B0 β) :
    MR.map f (msum M N) = msum (MR.map f M) (MR.map f N) := by
  funext p
  simp only [MR.map, msum]
  rw [← Matrix.submatrix_map, Matrix.fromBlocks_map]
  simp [Matrix.map_zero]

end MSum

/-! ### Base change of classes -/

/-- A chosen matrix form of a class. -/
noncomputable def RepCl.matForm (c : RepCl k B0) : MR k B0 c.dim :=
  (exists_ofM (Quotient.out c) (by rw [← RepCl.dim_mk, RepCl.mk_out])).choose

lemma RepCl.matForm_iso (c : RepCl k B0) : Nonempty (RepIso (Quotient.out c) (ofM c.matForm)) :=
  (exists_ofM (Quotient.out c) (by rw [← RepCl.dim_mk, RepCl.mk_out])).choose_spec

lemma RepCl.mk_matForm (c : RepCl k B0) : RepCl.mk (ofM c.matForm) = c := by
  conv_rhs => rw [← RepCl.mk_out c]
  exact (RepCl.mk_eq_iff.2 c.matForm_iso).symm

section Map

variable {L : Type} [Field L] (f : k →+* L)

/-- Base change of a class along `f`. -/
noncomputable def RepCl.map (c : RepCl k B0) : RepCl L B0 := RepCl.mk (ofM (MR.map f c.matForm))

lemma RepCl.map_of_iso {α : Fin n → ℕ} (M : MR k B0 α) {c : RepCl k B0} (hc : c = RepCl.mk (ofM M)) :
    c.map f = RepCl.mk (ofM (MR.map f M)) := by
  apply RepCl.mk_eq_iff.2
  apply iso_map' f
  rw [← RepCl.mk_eq_iff, RepCl.mk_matForm, hc]

lemma RepCl.map_mk {α : Fin n → ℕ} (M : MR k B0 α) :
    (RepCl.mk (ofM M)).map f = RepCl.mk (ofM (MR.map f M)) := RepCl.map_of_iso f M rfl

lemma RepCl.dim_map (c : RepCl k B0) : (c.map f).dim = c.dim := by
  change dimN (ofM (MR.map f c.matForm)) = c.dim
  rw [dimN_ofM]

lemma RepCl.map_add (c c' : RepCl k B0) : (c.add c').map f = (c.map f).add (c'.map f) := by
  have h1 : c.add c' = RepCl.mk (ofM (msum c.matForm c'.matForm)) := by
    conv_lhs => rw [← RepCl.mk_matForm c, ← RepCl.mk_matForm c', ← RepCl.mk_sum]
    exact RepCl.mk_eq_iff.2 ⟨(msumIso _ _).symm⟩
  rw [RepCl.map_of_iso f _ h1, MR.map_msum, RepCl.map, RepCl.map, ← RepCl.mk_sum]
  exact RepCl.mk_eq_iff.2 ⟨msumIso _ _⟩

lemma RepCl.map_zero : (RepCl.zero : RepCl k B0).map f = RepCl.zero := by
  have : (RepCl.zero : RepCl k B0) = RepCl.mk (ofM (0 : MR k B0 (0 : Fin n → ℕ))) := by
    apply RepCl.mk_eq_iff.2
    refine ⟨⟨fun i => LinearEquiv.ofFinrankEq _ _
      ((by simp [zeroRep] : finrank k ((zeroRep k B0).V i) = 0).trans (Module.finrank_fin_fun k).symm),
      fun i j a x => ?_⟩⟩
    funext y; exact Fin.elim0 y
  rw [RepCl.map_of_iso f _ this]
  apply RepCl.mk_eq_iff.2
  refine ⟨⟨fun i => LinearEquiv.ofFinrankEq _ _
      ((Module.finrank_fin_fun L).trans (by simp [zeroRep] : finrank L ((zeroRep L B0).V i) = 0).symm),
      fun i j a x => ?_⟩⟩
  funext y; exact Fin.elim0 y

/-- Indecomposability descends along field homomorphisms. -/
lemma RepCl.indec_of_map {c : RepCl k B0} (h : (c.map f).Indec) : c.Indec := by
  rw [← RepCl.mk_matForm c]
  exact isIndec_of_map f h

end Map

section Aut

variable (σ : k ≃+* k)

lemma RepCl.indec_map_aut (c : RepCl k B0) : (c.map (σ : k →+* k)).Indec ↔ c.Indec := by
  conv_rhs => rw [← RepCl.mk_matForm c]
  exact isIndec_map_aut_iff σ c.matForm

end Aut

/-! ### Classes are determined by their decompositions; sums of lists of classes -/

lemma RepCl.ext_dec {c c' : RepCl k B0} (h : c.dec = c'.dec) : c = c' := by
  rw [← RepCl.ofMs_dec c, ← RepCl.ofMs_dec c', h]

lemma RepCl.dec_of_indec {x : RepCl k B0} (hx : x.Indec) : x.dec = {x} := by
  induction x using Quotient.inductionOn with
  | h V =>
  have h1 : RepCl.mk V = RepCl.mk (sumList [V]) := RepCl.mk_eq_iff.2 ⟨(RepIso.sumZero V).symm⟩
  change (RepCl.mk V).dec = {RepCl.mk V}
  rw [h1, RepCl.dec_mk_sumList (by simpa using hx)]
  rw [← h1]; rfl

/-- Sum of a list of classes. -/
noncomputable def sumClL : List (RepCl k B0) → RepCl k B0
  | [] => RepCl.zero
  | x :: l => x.add (sumClL l)

lemma dec_sumClL (l : List (RepCl k B0)) (hl : ∀ x ∈ l, x.Indec) :
    (sumClL l).dec = (l : Multiset (RepCl k B0)) := by
  induction l with
  | nil => exact RepCl.dec_zero
  | cons x l ih =>
    rw [sumClL, RepCl.dec_add, RepCl.dec_of_indec (hl x (List.mem_cons_self ..)),
      ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    rfl

lemma eq_sumClL_dec (c : RepCl k B0) : c = sumClL c.dec.toList := by
  apply RepCl.ext_dec
  rw [dec_sumClL _ fun x hx => c.dec_indec x (Multiset.mem_toList.1 hx), Multiset.coe_toList]

lemma RepCl.map_sumClL {L : Type} [Field L] (f : k →+* L) (l : List (RepCl k B0)) :
    (sumClL l).map f = sumClL (l.map (RepCl.map f)) := by
  induction l with
  | nil => exact RepCl.map_zero f
  | cons x l ih => rw [sumClL, RepCl.map_add, ih]; rfl

lemma RepCl.map_map {L L' : Type} [Field L] [Field L'] (f : k →+* L) (g : L →+* L') (c : RepCl k B0) :
    (c.map f).map g = c.map (g.comp f) := by
  show (RepCl.mk (ofM (MR.map f c.matForm))).map g = _
  rw [RepCl.map_mk g, MR.map_map]
  rfl

lemma RepCl.dec_map_aut (σ : k ≃+* k) (c : RepCl k B0) :
    (c.map (σ : k →+* k)).dec = c.dec.map (RepCl.map (σ : k →+* k)) := by
  conv_lhs => rw [eq_sumClL_dec c, RepCl.map_sumClL]
  rw [dec_sumClL]
  · conv_rhs => rw [← Multiset.coe_toList c.dec]
    rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (RepCl.indec_map_aut σ y).2 (c.dec_indec y (Multiset.mem_toList.1 hy))

end QuiverMutation.KacThm
