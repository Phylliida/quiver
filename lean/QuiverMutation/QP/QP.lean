import QuiverMutation.QP.Cyclic

/-!
# Quivers with potentials, right-equivalence, direct sums, trivial and reduced QPs (DWZ I §4, AO §6.3)

* `GQP V k G r`: a `G`-graded QP: a quiver without loops (DWZ (4.1)), a grading `d`, and a potential `S`
  homogeneous of degree `r` (AO §6.3). Ungraded QPs (DWZ Def. 4.1) are the case of the zero grading, `r = 0`.
* `GRightEquiv P P'` (AO Def. after 6.5; DWZ Def. 4.2 for the zero grading): a graded `k`-algebra isomorphism
  `φ : CPA P.Q k ≃ CPA P'.Q k` fixing every `e_i` with `φ(S)` cyclically equivalent to `S'`.
* `GQP.sum` (direct sum, DWZ §4), `GQP.IsTrivial` (DWZ Def. 4.3), `GQP.IsReduced` (DWZ §4).
* `gArrows Q d i j`: the multiset of degrees of the arrows `i → j`.
  `gArrows_eq_of_rightEquiv`: graded right-equivalent QPs have the same graded arrow multisets
  (EULER-NOTE Lemma 2.2(1)); `card_trivial_block`: in a trivial graded QP the arrows `i → j` of degree `g` and the
  arrows `j → i` of degree `r - g` are equinumerous (EULER-NOTE Lemma 2.2(2)).
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

/-- DWZ (4.1): the quiver has no loops. -/
def Quiv.NoLoops (Q : Quiv V) : Prop := ∀ a, Q.hd a ≠ Q.tl a

/-- A **`G`-graded quiver with potential** homogeneous of degree `r` (AO §6.3): a quiver without loops
(DWZ (4.1)), an arrow grading, and a potential homogeneous of degree `r`. For `d = 0`, `r = 0` this is a QP in the
sense of DWZ Def. 4.1 (without the normalization (4.2), see the blueprint). -/
structure GQP (V : Type) [Fintype V] [DecidableEq V] (k : Type) [Field k] (G : Type) [AddCommGroup G] (r : G) where
  /-- The quiver. -/
  Q : Quiv V
  /-- The arrow grading. -/
  d : Q.Arr → G
  /-- The potential. -/
  S : CPA Q k
  noLoops : Q.NoLoops
  isPot : S.IsPot
  homog : IsHomog d r S

variable {r : G}

/-- **Graded right-equivalence** (AO §6.3; DWZ Def. 4.2 for the zero grading): a `k`-algebra isomorphism of
complete path algebras fixing the vertex idempotents, mapping homogeneous elements of degree `g` to homogeneous
elements of degree `g`, and sending `S` to a potential cyclically equivalent to `S'`. -/
def GRightEquiv (P P' : GQP V k G r) : Prop :=
  ∃ φ : CPA P.Q k ≃ₐ[k] CPA P'.Q k, (∀ i, φ (ev i) = ev i) ∧
    IsGradedMap P.d P'.d (φ : CPA P.Q k →ₐ[k] CPA P'.Q k) ∧ CycEquiv (φ P.S) P'.S

namespace GRightEquiv

lemma refl (P : GQP V k G r) : GRightEquiv P P :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun _ _ h => h, CycEquiv.refl _⟩

lemma symm {P P' : GQP V k G r} (h : GRightEquiv P P') : GRightEquiv P' P := by
  obtain ⟨φ, hφ, hg, hc⟩ := h
  have hψ : ∀ i, φ.symm (ev i) = ev i := by
    intro i; apply φ.injective; rw [AlgEquiv.apply_symm_apply, hφ]
  refine ⟨φ.symm, hψ, isGradedMap_symm φ hφ hg, ?_⟩
  have hfix : ∀ i, (φ.symm : CPA P'.Q k →ₐ[k] CPA P.Q k) (ev i) = ev i := hψ
  have := hc.symm.map (dataOf _ hfix)
  rw [← eq_hom _ hfix] at this
  have e : (φ.symm : CPA P'.Q k →ₐ[k] CPA P.Q k) (φ P.S) = P.S := φ.symm_apply_apply _
  rw [e] at this
  exact this

lemma trans {P P' P'' : GQP V k G r} (h : GRightEquiv P P') (h' : GRightEquiv P' P'') : GRightEquiv P P'' := by
  obtain ⟨φ, hφ, hg, hc⟩ := h
  obtain ⟨φ', hφ', hg', hc'⟩ := h'
  refine ⟨φ.trans φ', fun i => by simp [hφ, hφ'], fun g f hf => hg' _ _ (hg _ _ hf), ?_⟩
  have hfix : ∀ i, (φ' : CPA P'.Q k →ₐ[k] CPA P''.Q k) (ev i) = ev i := hφ'
  have := hc.map (dataOf _ hfix)
  rw [← eq_hom _ hfix] at this
  exact this.trans hc'

end GRightEquiv

/-! ### Direct sums -/

/-- The direct sum of two quivers on the same vertex set (disjoint union of the arrows). -/
def Quiv.sum (Q Q' : Quiv V) : Quiv V where
  Arr := Q.Arr ⊕ Q'.Arr
  hd := Sum.elim Q.hd Q'.hd
  tl := Sum.elim Q.tl Q'.tl

/-- The embedding of arrows `a ↦ inl a`. -/
noncomputable def inlData (Q Q' : Quiv V) : SubstData Q (Q.sum Q') k where
  x a := arr (Sum.inl a : (Q.sum Q').Arr)
  mem a := arr_mem_M_one _
  left a := ev_mul_arr (Q := Q.sum Q') (Sum.inl a)
  right a := arr_mul_ev (Q := Q.sum Q') (Sum.inl a)

/-- The embedding of arrows `a ↦ inr a`. -/
noncomputable def inrData (Q Q' : Quiv V) : SubstData Q' (Q.sum Q') k where
  x a := arr (Sum.inr a : (Q.sum Q').Arr)
  mem a := arr_mem_M_one _
  left a := ev_mul_arr (Q := Q.sum Q') (Sum.inr a)
  right a := arr_mul_ev (Q := Q.sum Q') (Sum.inr a)

lemma isGraded_inlData {Q Q' : Quiv V} (d : Q.Arr → G) (d' : Q'.Arr → G) :
    (inlData Q Q' (k := k)).IsGraded d (Sum.elim d d') := fun a => isHomog_arr (Q := Q.sum Q') (Sum.inl a)

lemma isGraded_inrData {Q Q' : Quiv V} (d : Q.Arr → G) (d' : Q'.Arr → G) :
    (inrData Q Q' (k := k)).IsGraded d' (Sum.elim d d') := fun a => isHomog_arr (Q := Q.sum Q') (Sum.inr a)

/-- The direct sum `(A, S) ⊕ (A', S') = (A ⊕ A', S + S')` of graded QPs (DWZ §4). -/
noncomputable def GQP.sum (P P' : GQP V k G r) : GQP V k G r where
  Q := P.Q.sum P'.Q
  d := Sum.elim P.d P'.d
  S := (inlData P.Q P'.Q).hom P.S + (inrData P.Q P'.Q).hom P'.S
  noLoops a := by
    cases a with
    | inl a => exact P.noLoops a
    | inr a => exact P'.noLoops a
  isPot := (P.isPot.map _).add (P'.isPot.map _)
  homog := ((isGraded_inlData P.d P'.d).hom _ _ P.homog).add ((isGraded_inrData P.d P'.d).hom _ _ P'.homog)

/-! ### Trivial and reduced QPs -/

/-- A QP is **trivial** (DWZ Def. 4.3) if `S ∈ A²` and `∂S = A`, i.e. the cyclic derivatives `∂_a S` span the
arrow span `A`. -/
def GQP.IsTrivial (P : GQP V k G r) : Prop :=
  lenComp 2 P.S = P.S ∧
    Submodule.span k (Set.range fun a => cder a P.S) = Submodule.span k (Set.range (arr : P.Q.Arr → CPA P.Q k))

/-- A QP is **reduced** (DWZ §4) if `S⁽²⁾ = 0`, i.e. `S ∈ 𝔪³`. -/
def GQP.IsReduced (P : GQP V k G r) : Prop := lenComp 2 P.S = 0

/-! ### Graded arrow multisets -/

/-- `gArrows Q d i j`: the multiset of degrees of the arrows `i → j` (source `i`, target `j`). -/
def gArrows (Q : Quiv V) (d : Q.Arr → G) (i j : V) : Multiset G :=
  (univ.filter fun a => Q.tl a = i ∧ Q.hd a = j).val.map d

lemma count_gArrows (Q : Quiv V) (d : Q.Arr → G) (i j : V) (g : G) :
    (gArrows Q d i j).count g = (univ.filter fun a => (Q.tl a, Q.hd a, d a) = (i, j, g)).card := by
  rw [gArrows, Multiset.count_map, ← Finset.filter_val, Finset.filter_filter, Finset.card_val]
  congr 1
  ext a; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩

lemma gArrows_ext {Q Q' : Quiv V} {d : Q.Arr → G} {d' : Q'.Arr → G}
    (h : ∀ t : V × V × G, (univ.filter fun a => (Q.tl a, Q.hd a, d a) = t).card =
      (univ.filter fun b => (Q'.tl b, Q'.hd b, d' b) = t).card) : gArrows Q d = gArrows Q' d' := by
  funext i j
  ext g
  rw [count_gArrows, count_gArrows, h]

/-- Linear algebra: a matrix with a right inverse that maps block `t` into block `t` has at most as many rows as
columns in each block. -/
theorem card_le_of_block {α β B : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq B]
    (τ : α → B) (τ' : β → B) (L : Matrix α β k) (N : Matrix β α k) (h : L * N = 1)
    (hL : ∀ a b, L a b ≠ 0 → τ' b = τ a) (t : B) :
    (univ.filter fun a => τ a = t).card ≤ (univ.filter fun b => τ' b = t).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let v : {a // τ a = t} → ({b // τ' b = t} → k) := fun a b => L a.1 b.1
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a0
    have hcol : ∀ b : β, ∑ a : {a // τ a = t}, c a * L a.1 b = 0 := by
      intro b
      by_cases hb : τ' b = t
      · have := congrFun hc ⟨b, hb⟩
        simpa [v, Finset.sum_apply] using this
      · refine Finset.sum_eq_zero fun a _ => ?_
        have : L a.1 b = 0 := by
          by_contra hne; exact hb ((hL _ _ hne).trans a.2)
        rw [this, mul_zero]
    have e : c a0 = ∑ a : {a // τ a = t}, c a * (L * N) a.1 a0.1 := by
      rw [h]
      simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single a0]
      · simp
      · intro a _ ha
        rw [if_neg (fun h' => ha (Subtype.ext h')), mul_zero]
      · simp
    rw [e]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    calc ∑ a : {a // τ a = t}, c a * (L a.1 b * N b a0.1)
        = (∑ a : {a // τ a = t}, c a * L a.1 b) * N b a0.1 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hcol b, zero_mul]
  have := hli.fintype_card_le_finrank
  simpa using this

section Invariance

variable {Q Q' : Quiv V} {d : Q.Arr → G} {d' : Q'.Arr → G}

lemma card_block_le_of_iso (φ : CPA Q k ≃ₐ[k] CPA Q' k) (hφ : ∀ i, φ (ev i) = ev i)
    (hg : IsGradedMap d d' (φ : CPA Q k →ₐ[k] CPA Q' k)) (t : V × V × G) :
    (univ.filter fun a => (Q.tl a, Q.hd a, d a) = t).card ≤
      (univ.filter fun b => (Q'.tl b, Q'.hd b, d' b) = t).card := by
  have hφ' : ∀ i, (φ : CPA Q k →ₐ[k] CPA Q' k) (ev i) = ev i := hφ
  set x := dataOf (φ : CPA Q k →ₐ[k] CPA Q' k) hφ'
  have hx : x.IsGraded d d' := isGraded_dataOf _ hφ' hg
  have hbij : Function.Bijective x.hom := by
    rw [← eq_hom _ hφ']; exact φ.bijective
  obtain ⟨N, h1, -⟩ := x.linPart_inv_of_bijective hbij
  refine card_le_of_block _ _ x.linPart N h1 (fun a b hab => ?_) t
  obtain ⟨e1, e2⟩ := x.linPart_block hab
  rw [e1, e2, hx.linPart hab]

/-- **Graded right-equivalence preserves graded arrow multisets** (EULER-NOTE Lemma 2.2(1), [C, Lemma 3.9]):
the linear part of a graded right-equivalence is an invertible block matrix for the blocks
`(source, target, degree)`. -/
theorem gArrows_eq_of_iso (φ : CPA Q k ≃ₐ[k] CPA Q' k) (hφ : ∀ i, φ (ev i) = ev i)
    (hg : IsGradedMap d d' (φ : CPA Q k →ₐ[k] CPA Q' k)) : gArrows Q d = gArrows Q' d' := by
  have hψ : ∀ i, φ.symm (ev i) = ev i := by
    intro i; apply φ.injective; rw [AlgEquiv.apply_symm_apply, hφ]
  refine gArrows_ext fun t => le_antisymm (card_block_le_of_iso φ hφ hg t)
    (card_block_le_of_iso φ.symm hψ (isGradedMap_symm φ hφ hg) t)

end Invariance

theorem gArrows_eq_of_rightEquiv {P P' : GQP V k G r} (h : GRightEquiv P P') : gArrows P.Q P.d = gArrows P'.Q P'.d := by
  obtain ⟨φ, hφ, hg, -⟩ := h
  exact gArrows_eq_of_iso φ hφ hg

/-- The graded arrow multiset of a direct sum is the sum (EULER-NOTE Lemma 2.2(5)). -/
theorem gArrows_sum (P P' : GQP V k G r) (i j : V) :
    gArrows (P.sum P').Q (P.sum P').d i j = gArrows P.Q P.d i j + gArrows P'.Q P'.d i j := by
  have huniv : (univ : Finset (P.sum P').Q.Arr) = (univ : Finset P.Q.Arr).disjSum (univ : Finset P'.Q.Arr) := by
    ext a
    constructor <;> intro _ <;> first | exact Finset.mem_univ _ | (cases a <;> simp)
  unfold gArrows
  rw [Finset.filter_val, huniv, Finset.val_disjSum, Multiset.disjSum]
  show Multiset.map (Sum.elim P.d P'.d) (Multiset.filter (fun a : P.Q.Arr ⊕ P'.Q.Arr =>
    Sum.elim P.Q.tl P'.Q.tl a = i ∧ Sum.elim P.Q.hd P'.Q.hd a = j)
      (Multiset.map Sum.inl univ.val + Multiset.map Sum.inr univ.val)) = _
  simp only [Multiset.filter_add, Multiset.filter_map, Multiset.map_add, Multiset.map_map, Finset.filter_val]
  rfl

/-! ### Trivial graded QPs have balanced arrows -/

/-- In a trivial graded QP, for all `i j g`, the arrows `i → j` of degree `g` and the arrows `j → i` of degree
`r - g` are equinumerous (EULER-NOTE Lemma 2.2(2)). -/
theorem card_trivial_block {P : GQP V k G r} (hP : P.IsTrivial) (i j : V) (g : G) :
    (univ.filter fun a => (P.Q.tl a, P.Q.hd a, P.d a) = (i, j, g)).card =
      (univ.filter fun b => (P.Q.tl b, P.Q.hd b, P.d b) = (j, i, r - g)).card := by
  -- the matrix of the degree-one parts of the cyclic derivatives
  let Mx : Matrix P.Q.Arr P.Q.Arr k := fun a b => (cder a P.S).coeff (Path.ofArr b)
  have hspan : ∀ b, arr b ∈ Submodule.span k (Set.range fun a => cder a P.S) := by
    intro b; rw [hP.2]; exact Submodule.subset_span ⟨b, rfl⟩
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun k).mp (hspan b)
  have hCM : (Matrix.of fun b a => C b a) * Mx = 1 := by
    ext b b'
    simp only [Matrix.mul_apply, Matrix.of_apply, Mx]
    have := congrArg (fun f => f.coeff (Path.ofArr b')) (hC b)
    simp only [coeff_sum, coeff_smul] at this
    rw [this, coeff_arr_ofArr, Matrix.one_apply]
  have hMC : Mx * (Matrix.of fun b a => C b a) = 1 := mul_eq_one_comm.mp hCM
  have hblock : ∀ a b, Mx a b ≠ 0 →
      (P.Q.hd b, P.Q.tl b, r - P.d b) = (P.Q.tl a, P.Q.hd a, P.d a) := by
    intro a b hab
    simp only [Mx, coeff_cder] at hab
    split_ifs at hab with hc
    · obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      have hdeg := P.homog _ hn
      have hrot : ∀ m (p : Path P.Q), (Path.rot^[m] p).deg P.d = p.deg P.d := by
        intro m p
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Path.deg_rot, ih]
      rw [hrot] at hdeg
      simp only [Path.deg, Path.cons, Path.ofArr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hdeg
      simp only [Path.ofArr] at hc
      simp only [Prod.mk.injEq]
      refine ⟨hc.1.symm, hc.2, ?_⟩
      exact sub_eq_of_eq_add hdeg.symm
    · exact absurd rfl hab
  have h1 := card_le_of_block (fun a => (P.Q.tl a, P.Q.hd a, P.d a))
    (fun b => (P.Q.hd b, P.Q.tl b, r - P.d b)) Mx _ hMC hblock (i, j, g)
  have h2 := card_le_of_block (fun a => (P.Q.tl a, P.Q.hd a, P.d a))
    (fun b => (P.Q.hd b, P.Q.tl b, r - P.d b)) Mx _ hMC hblock (j, i, r - g)
  have e1 : (univ.filter fun b => (P.Q.hd b, P.Q.tl b, r - P.d b) = (i, j, g)) =
      univ.filter fun b => (P.Q.tl b, P.Q.hd b, P.d b) = (j, i, r - g) := by
    ext b; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by rw [← h3]; abel⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by rw [h3]; abel⟩
  have e2 : (univ.filter fun b => (P.Q.hd b, P.Q.tl b, r - P.d b) = (j, i, r - g)) =
      univ.filter fun b => (P.Q.tl b, P.Q.hd b, P.d b) = (i, j, g) := by
    ext b; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by rw [sub_right_inj] at h3; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by rw [h3]⟩
  rw [e1] at h1
  rw [e2] at h2
  exact le_antisymm h1 h2

end QuiverMutation.QP
