import QuiverMutation.Gabriel.KSUniq
import QuiverMutation.Gabriel.KacCount

/-!
# Kac's theorem, step S2: the number of indecomposables over `F_q` does not depend on the orientation

[Kac80] V. G. Kac, *Infinite root systems, representations of graphs and invariant theory*, Invent. Math. 56
(1980), 57–92, §1.

* `RepCl k B0`: isomorphism classes of finite-dimensional representations (quotient of `Rep k B0` by `≅`),
  with dimension vector `RepCl.dim` and indecomposability `RepCl.Indec`.
* `RepCl.dec`: the Krull–Schmidt decomposition `c ↦ multiset of indecomposable classes` (well defined by
  `ks_unique`), inverse to `RepCl.ofMs` (direct sum).
* Matrix bridge: `ofMat M` (the representation with matrices `M`), `orbitEquiv`: `GL_α`-orbits on `Rep_α(F)` ↔
  classes of dimension `α`.
* `kac_indec_orientation`: over a finite field, the number of isomorphism classes of indecomposable
  representations of dimension `α` depends only on the underlying graph (K1 `kac_orbits_orientation` + KS,
  by strong induction on `α`).
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Sums of lists -/

lemma sumList_perm {L L' : List (Rep k B0)} (h : L.Perm L') :
    Nonempty (RepIso (sumList L) (sumList L')) := by
  induction h with
  | nil => exact ⟨RepIso.refl _⟩
  | cons x _ ih => exact ⟨RepIso.sumCongr (RepIso.refl x) ih.some⟩
  | swap x y L => exact ⟨RepIso.sumSwap3 y x (sumList L)⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.some.trans ih2.some⟩

lemma sumList_forall₂ {L L' : List (Rep k B0)}
    (h : List.Forall₂ (fun X Y => Nonempty (RepIso X Y)) L L') :
    Nonempty (RepIso (sumList L) (sumList L')) := by
  induction h with
  | nil => exact ⟨RepIso.refl _⟩
  | cons hxy _ ih => exact ⟨RepIso.sumCongr hxy.some ih.some⟩

/-- Dimension vector with values in `ℕ`. -/
noncomputable def dimN (V : Rep k B0) : Fin n → ℕ := fun i => finrank k (V.V i)

lemma dimN_of_iso {V W : Rep k B0} (φ : RepIso V W) : dimN V = dimN W :=
  funext fun i => (φ.e i).finrank_eq

lemma dimN_sum (X Y : Rep k B0) : dimN (X.sum Y) = dimN X + dimN Y := by
  funext i
  change finrank k (X.V i × Y.V i) = _
  rw [Module.finrank_prod]; rfl

lemma dimN_zeroRep : dimN (zeroRep k B0) = 0 := by
  funext i; simp [dimN, zeroRep]

lemma dimN_sumList (L : List (Rep k B0)) : dimN (sumList L) = (L.map dimN).sum := by
  induction L with
  | nil => exact dimN_zeroRep
  | cons X L ih => simp [sumList, dimN_sum, ih]

lemma isZero_iff_dimN {V : Rep k B0} : V.IsZero ↔ dimN V = 0 := by
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [Rep.dimv, Pi.zero_apply, Nat.cast_eq_zero] at this
    exact this
  · intro h; funext i
    have := congrFun h i
    simp only [dimN, Pi.zero_apply] at this
    simp [Rep.dimv, this]

lemma IsIndec.dimN_ne_zero {V : Rep k B0} (h : IsIndec V) : dimN V ≠ 0 :=
  fun h0 => h.not_isZero (isZero_iff_dimN.2 h0)

/-! ### Isomorphism classes -/

variable (k B0) in
/-- Isomorphism of representations as a setoid. -/
def isoSetoid : Setoid (Rep k B0) where
  r V W := Nonempty (RepIso V W)
  iseqv := ⟨fun V => ⟨RepIso.refl V⟩, fun h => ⟨h.some.symm⟩, fun h1 h2 => ⟨h1.some.trans h2.some⟩⟩

variable (k B0) in
/-- Isomorphism classes of finite-dimensional representations. -/
def RepCl : Type 1 := Quotient (isoSetoid k B0)

/-- The class of a representation. -/
def RepCl.mk (V : Rep k B0) : RepCl k B0 := Quotient.mk (isoSetoid k B0) V

lemma RepCl.mk_eq_iff {V W : Rep k B0} : RepCl.mk V = RepCl.mk W ↔ Nonempty (RepIso V W) :=
  Quotient.eq (r := isoSetoid k B0)

lemma RepCl.mk_out (c : RepCl k B0) : RepCl.mk (Quotient.out c) = c := Quotient.out_eq c

lemma RepCl.out_mk (V : Rep k B0) : Nonempty (RepIso (Quotient.out (RepCl.mk V)) V) :=
  RepCl.mk_eq_iff.1 (RepCl.mk_out _)

/-- Dimension vector of a class. -/
noncomputable def RepCl.dim : RepCl k B0 → (Fin n → ℕ) :=
  Quotient.lift dimN fun _ _ h => dimN_of_iso h.some

/-- Indecomposability of a class. -/
def RepCl.Indec : RepCl k B0 → Prop :=
  Quotient.lift IsIndec fun _ _ h =>
    propext ⟨fun hV => hV.of_iso h.some, fun hW => hW.of_iso h.some.symm⟩

@[simp] lemma RepCl.dim_mk (V : Rep k B0) : (RepCl.mk V).dim = dimN V := rfl

@[simp] lemma RepCl.indec_mk (V : Rep k B0) : (RepCl.mk V).Indec ↔ IsIndec V := Iff.rfl

lemma RepCl.Indec.dim_ne_zero {c : RepCl k B0} (h : c.Indec) : c.dim ≠ 0 := by
  induction c using Quotient.inductionOn with
  | h V => exact IsIndec.dimN_ne_zero h

variable (k B0) in
/-- Isomorphism classes of representations of dimension `α`. -/
def DimCl (α : Fin n → ℕ) := {c : RepCl k B0 // c.dim = α}

variable (k B0) in
/-- Isomorphism classes of indecomposable representations of dimension `α`. -/
def IndCl (α : Fin n → ℕ) := {c : RepCl k B0 // c.dim = α ∧ c.Indec}

/-! ### Krull–Schmidt on classes -/

/-- A chosen decomposition into indecomposables. -/
noncomputable def decomp (V : Rep k B0) : List (Rep k B0) := (exists_decomp _ V rfl).choose

lemma decomp_indec (V : Rep k B0) : ∀ W ∈ decomp V, IsIndec W := (exists_decomp _ V rfl).choose_spec.1

lemma decomp_iso (V : Rep k B0) : Nonempty (RepIso V (sumList (decomp V))) :=
  (exists_decomp _ V rfl).choose_spec.2

lemma map_mk_eq_of_forall₂ {L M : List (Rep k B0)}
    (h : List.Forall₂ (fun X Y => Nonempty (RepIso X Y)) L M) : L.map RepCl.mk = M.map RepCl.mk := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp only [List.map_cons, ih, RepCl.mk_eq_iff.2 hxy]

lemma map_mk_eq_of_ks {L L' : List (Rep k B0)} (hL : ∀ X ∈ L, IsIndec X) (hL' : ∀ Y ∈ L', IsIndec Y)
    (φ : RepIso (sumList L) (sumList L')) :
    ((L.map RepCl.mk : List (RepCl k B0)) : Multiset (RepCl k B0)) = (L'.map RepCl.mk : List _) := by
  obtain ⟨M, hM, h2⟩ := ks_unique L L' hL hL' φ
  rw [map_mk_eq_of_forall₂ h2]
  exact Multiset.coe_eq_coe.2 (hM.map _)

/-- The multiset of classes of the summands of `V`. -/
noncomputable def decCl (V : Rep k B0) : Multiset (RepCl k B0) :=
  ((decomp V).map RepCl.mk : List (RepCl k B0))

lemma decCl_eq_of_iso {V W : Rep k B0} (φ : RepIso V W) : decCl V = decCl W :=
  map_mk_eq_of_ks (decomp_indec V) (decomp_indec W)
    ((decomp_iso V).some.symm.trans (φ.trans (decomp_iso W).some))

lemma decCl_eq_of_sumList {V : Rep k B0} {L : List (Rep k B0)} (hL : ∀ X ∈ L, IsIndec X)
    (φ : RepIso V (sumList L)) : decCl V = ((L.map RepCl.mk : List (RepCl k B0)) : Multiset _) :=
  map_mk_eq_of_ks (decomp_indec V) hL ((decomp_iso V).some.symm.trans φ)

/-- Krull–Schmidt decomposition of a class. -/
noncomputable def RepCl.dec : RepCl k B0 → Multiset (RepCl k B0) :=
  Quotient.lift decCl fun _ _ h => decCl_eq_of_iso h.some

/-- Direct sum of a multiset of classes. -/
noncomputable def RepCl.ofMs (s : Multiset (RepCl k B0)) : RepCl k B0 :=
  RepCl.mk (sumList (s.toList.map Quotient.out))

lemma RepCl.dec_indec (c : RepCl k B0) : ∀ x ∈ c.dec, x.Indec := by
  induction c using Quotient.inductionOn with
  | h V =>
    intro x hx
    change x ∈ (((decomp V).map RepCl.mk : List (RepCl k B0)) : Multiset (RepCl k B0)) at hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    obtain ⟨W, hW, rfl⟩ := hx
    exact decomp_indec V W hW

lemma RepCl.dim_eq_sum (c : RepCl k B0) : c.dim = (c.dec.map RepCl.dim).sum := by
  induction c using Quotient.inductionOn with
  | h V =>
    change dimN V = ((((decomp V).map RepCl.mk : List (RepCl k B0)) :
      Multiset (RepCl k B0)).map RepCl.dim).sum
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_map, dimN_of_iso (decomp_iso V).some,
      dimN_sumList]
    rfl

lemma RepCl.ofMs_dec (c : RepCl k B0) : RepCl.ofMs c.dec = c := by
  induction c using Quotient.inductionOn with
  | h V =>
    change RepCl.mk (sumList (((((decomp V).map RepCl.mk : List (RepCl k B0)) :
      Multiset (RepCl k B0))).toList.map Quotient.out)) = RepCl.mk V
    rw [RepCl.mk_eq_iff]
    have hp : ((((decomp V).map RepCl.mk : List (RepCl k B0)) : Multiset (RepCl k B0))).toList.Perm
        ((decomp V).map RepCl.mk) := Multiset.coe_eq_coe.1 (Multiset.coe_toList _)
    obtain ⟨φ1⟩ := sumList_perm (hp.map Quotient.out)
    have h2 : List.Forall₂ (fun X Y => Nonempty (RepIso X Y))
        (((decomp V).map RepCl.mk).map Quotient.out) (decomp V) := by
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_left_iff.2 ?_)
      exact List.forall₂_same.2 fun W _ => RepCl.out_mk W
    obtain ⟨φ2⟩ := sumList_forall₂ h2
    exact ⟨φ1.trans (φ2.trans (decomp_iso V).some.symm)⟩

lemma RepCl.dec_ofMs (s : Multiset (RepCl k B0)) (hs : ∀ x ∈ s, x.Indec) : (RepCl.ofMs s).dec = s := by
  change decCl (sumList (s.toList.map Quotient.out)) = s
  have hL : ∀ X ∈ s.toList.map Quotient.out, IsIndec X := by
    intro X hX
    rw [List.mem_map] at hX
    obtain ⟨x, hx, rfl⟩ := hX
    have := hs x (Multiset.mem_toList.1 hx)
    rw [← RepCl.mk_out x] at this
    exact this
  rw [decCl_eq_of_sumList hL (RepIso.refl _)]
  simp only [List.map_map, Function.comp_def, RepCl.mk_out]
  have h3 : ∀ l : List (RepCl k B0), List.map (fun x : RepCl k B0 => x) l = l := fun l => List.map_id l
  exact (congrArg (fun l : List (RepCl k B0) => (l : Multiset (RepCl k B0))) (h3 _)).trans
    (Multiset.coe_toList s)

/-! ### Counting -/

variable (k B0) in
/-- Multisets of indecomposable classes with total dimension `α`. -/
def MsCl (α : Fin n → ℕ) :=
  {s : Multiset (RepCl k B0) // (∀ x ∈ s, x.Indec) ∧ (s.map RepCl.dim).sum = α}

/-- Krull–Schmidt: classes of dimension `α` ↔ multisets of indecomposable classes of total dimension `α`. -/
noncomputable def decEquiv (α : Fin n → ℕ) : DimCl k B0 α ≃ MsCl k B0 α where
  toFun c := ⟨c.1.dec, c.1.dec_indec, c.1.dim_eq_sum.symm.trans c.2⟩
  invFun s := ⟨RepCl.ofMs s.1, by rw [RepCl.dim_eq_sum, RepCl.dec_ofMs s.1 s.2.1, s.2.2]⟩
  left_inv c := Subtype.ext (RepCl.ofMs_dec c.1)
  right_inv s := Subtype.ext (RepCl.dec_ofMs s.1 s.2.1)

variable (k B0) in
/-- Multisets of total dimension `α` without a summand of dimension `α`. -/
def RestCl (α : Fin n → ℕ) := {s : MsCl k B0 α // ∀ x ∈ s.1, x.dim ≠ α}

lemma MsCl.le_of_mem {α : Fin n → ℕ} (s : MsCl k B0 α) {x : RepCl k B0} (hx : x ∈ s.1) : x.dim ≤ α := by
  rw [← s.2.2]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx)

lemma MsCl.eq_single {α : Fin n → ℕ} (s : MsCl k B0 α) {x : RepCl k B0} (hx : x ∈ s.1)
    (hxα : x.dim = α) : s.1 = {x} := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  have h := s.2.2
  rw [ht, Multiset.map_cons, Multiset.sum_cons, hxα] at h
  have h0 : (t.map RepCl.dim).sum = 0 := by
    have := congrArg (fun v => v - α) h
    simpa using this
  have : t = 0 := by
    by_contra htz
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero htz
    have hy0 : y.dim ≤ (t.map RepCl.dim).sum := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hy)
    rw [h0] at hy0
    exact (s.2.1 y (ht ▸ Multiset.mem_cons_of_mem hy)).dim_ne_zero (le_antisymm hy0 (zero_le _))
  rw [ht, this]; rfl

/-- Splitting off the indecomposable classes of dimension `α`. -/
noncomputable def splitEquiv (α : Fin n → ℕ) (hα : α ≠ 0) :
    MsCl k B0 α ≃ IndCl k B0 α ⊕ RestCl k B0 α := by
  classical
  exact
  { toFun := fun s => if h : ∃ x ∈ s.1, x.dim = α then
        Sum.inl ⟨h.choose, h.choose_spec.2, s.2.1 _ h.choose_spec.1⟩
      else Sum.inr ⟨s, fun x hx hxα => h ⟨x, hx, hxα⟩⟩
    invFun := fun t => match t with
      | Sum.inl x => ⟨{x.1}, by simpa using x.2.2, by simpa using x.2.1⟩
      | Sum.inr r => r.1
    left_inv := fun s => by
      by_cases h : ∃ x ∈ s.1, x.dim = α
      · simp only [dif_pos h]
        exact Subtype.ext (s.eq_single h.choose_spec.1 h.choose_spec.2).symm
      · simp only [dif_neg h]
    right_inv := fun t => by
      rcases t with x | r
      · have h : ∃ y ∈ ({x.1} : Multiset (RepCl k B0)), y.dim = α := ⟨x.1, by simp, x.2.1⟩
        simp only [dif_pos h]
        congr 1
        apply Subtype.ext
        have := h.choose_spec.1
        simpa using this
      · have h : ¬ ∃ x ∈ r.1.1, x.dim = α := fun ⟨x, hx, hxα⟩ => r.2 x hx hxα
        simp only [dif_neg h]
        rfl }

lemma not_indCl_zero : IsEmpty (IndCl k B0 0) :=
  ⟨fun c => c.2.2.dim_ne_zero c.2.1⟩

section Transfer

variable {B1 : Mat n} (α : Fin n → ℕ)
  (e : ∀ β : Fin n → ℕ, β ≤ α → β ≠ α → IndCl k B0 β ≃ IndCl k B1 β)

/-- Transport of indecomposable classes of dimension `< α`. -/
noncomputable def trF (c : RepCl k B0) : RepCl k B1 := by
  classical
  exact if h : c.dim ≤ α ∧ c.dim ≠ α ∧ c.Indec then (e c.dim h.1 h.2.1 ⟨c, rfl, h.2.2⟩).1
    else RepCl.mk (zeroRep k B1)

/-- Inverse transport. -/
noncomputable def trG (c : RepCl k B1) : RepCl k B0 := by
  classical
  exact if h : c.dim ≤ α ∧ c.dim ≠ α ∧ c.Indec then ((e c.dim h.1 h.2.1).symm ⟨c, rfl, h.2.2⟩).1
    else RepCl.mk (zeroRep k B0)

lemma trF_apply {β : Fin n → ℕ} (hβ : β ≤ α) (hne : β ≠ α) (x : IndCl k B0 β) :
    trF α e x.1 = (e β hβ hne x).1 := by
  obtain ⟨x, hx, hxi⟩ := x
  subst hx
  unfold trF
  rw [dif_pos ⟨hβ, hne, hxi⟩]

lemma trG_apply {β : Fin n → ℕ} (hβ : β ≤ α) (hne : β ≠ α) (x : IndCl k B1 β) :
    trG α e x.1 = ((e β hβ hne).symm x).1 := by
  obtain ⟨x, hx, hxi⟩ := x
  subst hx
  unfold trG
  rw [dif_pos ⟨hβ, hne, hxi⟩]

lemma trG_trF {c : RepCl k B0} (h1 : c.dim ≤ α) (h2 : c.dim ≠ α) (h3 : c.Indec) :
    trG α e (trF α e c) = c := by
  have := trF_apply α e h1 h2 ⟨c, rfl, h3⟩
  simp only at this
  rw [this, trG_apply α e h1 h2]
  simp

lemma trF_trG {c : RepCl k B1} (h1 : c.dim ≤ α) (h2 : c.dim ≠ α) (h3 : c.Indec) :
    trF α e (trG α e c) = c := by
  have := trG_apply α e h1 h2 ⟨c, rfl, h3⟩
  simp only at this
  rw [this, trF_apply α e h1 h2]
  simp

lemma trF_prop {c : RepCl k B0} (h1 : c.dim ≤ α) (h2 : c.dim ≠ α) (h3 : c.Indec) :
    (trF α e c).dim = c.dim ∧ (trF α e c).Indec := by
  rw [trF_apply α e h1 h2 ⟨c, rfl, h3⟩]
  exact (e c.dim h1 h2 ⟨c, rfl, h3⟩).2

lemma trG_prop {c : RepCl k B1} (h1 : c.dim ≤ α) (h2 : c.dim ≠ α) (h3 : c.Indec) :
    (trG α e c).dim = c.dim ∧ (trG α e c).Indec := by
  rw [trG_apply α e h1 h2 ⟨c, rfl, h3⟩]
  exact ((e c.dim h1 h2).symm ⟨c, rfl, h3⟩).2

/-- The remainders correspond, given bijections in all smaller dimensions. -/
noncomputable def restEquiv : RestCl k B0 α ≃ RestCl k B1 α where
  toFun r := by
    refine ⟨⟨r.1.1.map (trF α e), ?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact (trF_prop α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)).2
    · rw [Multiset.map_map]
      refine Eq.trans ?_ r.1.2.2
      congr 1
      refine Multiset.map_congr rfl fun x hx => ?_
      exact (trF_prop α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)).1
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      intro hc
      exact r.2 x hx ((trF_prop α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)).1 ▸ hc)
  invFun r := by
    refine ⟨⟨r.1.1.map (trG α e), ?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact (trG_prop α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)).2
    · rw [Multiset.map_map]
      refine Eq.trans ?_ r.1.2.2
      congr 1
      refine Multiset.map_congr rfl fun x hx => ?_
      exact (trG_prop α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)).1
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      intro hc
      exact r.2 x hx ((trG_prop α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)).1 ▸ hc)
  left_inv r := by
    apply Subtype.ext; apply Subtype.ext
    change (r.1.1.map (trF α e)).map (trG α e) = r.1.1
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id r.1.1]
    exact Multiset.map_congr rfl fun x hx =>
      trG_trF α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)
  right_inv r := by
    apply Subtype.ext; apply Subtype.ext
    change (r.1.1.map (trG α e)).map (trF α e) = r.1.1
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id r.1.1]
    exact Multiset.map_congr rfl fun x hx =>
      trF_trG α e (r.1.le_of_mem hx) (r.2 x hx) (r.1.2.1 x hx)

end Transfer

/-! ### Matrix representations -/

section Mat

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The representation with arrow matrices `M`. -/
def ofMat {α : Fin n → ℕ} (M : RepSp F B0 α) : Rep F B0 where
  V i := Fin (α i) → F
  arr i j a := Matrix.toLin' (M ⟨i, j, a⟩)

lemma dimN_ofMat {α : Fin n → ℕ} (M : RepSp F B0 α) : dimN (ofMat M) = α := by
  funext i; exact Module.finrank_fin_fun F

/-- Change of basis gives an isomorphism. -/
def isoOfGL {α : Fin n → ℕ} (g : GLα F α) (M : RepSp F B0 α) : RepIso (ofMat M) (ofMat (g • M)) where
  e i := LinearEquiv.ofLinear (Matrix.toLin' (gm g i)) (Matrix.toLin' (gmi g i))
    (LinearMap.ext fun x => by
      change (gm g i) *ᵥ ((gmi g i) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, gm_mul_gmi, Matrix.one_mulVec])
    (LinearMap.ext fun x => by
      change (gmi g i) *ᵥ ((gm g i) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, gmi_mul_gm, Matrix.one_mulVec])
  comm i j a x := by
    change Matrix.toLin' ((g • M) ⟨i, j, a⟩) (Matrix.toLin' (gm g i) x) =
      Matrix.toLin' (gm g j) (Matrix.toLin' (M ⟨i, j, a⟩) x)
    rw [rep_smul_apply]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, gmi_mul_gm, Matrix.mul_one]

/-- The vertex maps of an isomorphism of matrix representations, as linear maps of `Fᵐ`. -/
def eL {α : Fin n → ℕ} {M M' : RepSp F B0 α} (φ : RepIso (ofMat M) (ofMat M')) (i : Fin n) :
    (Fin (α i) → F) →ₗ[F] (Fin (α i) → F) :=
  ((φ.e i : (ofMat M).V i →ₗ[F] (ofMat M').V i) : (Fin (α i) → F) →ₗ[F] (Fin (α i) → F))

/-- The inverse vertex maps. -/
def eLs {α : Fin n → ℕ} {M M' : RepSp F B0 α} (φ : RepIso (ofMat M) (ofMat M')) (i : Fin n) :
    (Fin (α i) → F) →ₗ[F] (Fin (α i) → F) :=
  (((φ.e i).symm : (ofMat M').V i →ₗ[F] (ofMat M).V i) : (Fin (α i) → F) →ₗ[F] (Fin (α i) → F))

lemma eL_comp_eLs {α : Fin n → ℕ} {M M' : RepSp F B0 α} (φ : RepIso (ofMat M) (ofMat M'))
    (i : Fin n) : eL φ i ∘ₗ eLs φ i = LinearMap.id :=
  LinearMap.ext fun x => (φ.e i).apply_symm_apply x

lemma eLs_comp_eL {α : Fin n → ℕ} {M M' : RepSp F B0 α} (φ : RepIso (ofMat M) (ofMat M'))
    (i : Fin n) : eLs φ i ∘ₗ eL φ i = LinearMap.id :=
  LinearMap.ext fun x => (φ.e i).symm_apply_apply x

/-- The base change matrices of an isomorphism of matrix representations. -/
noncomputable def glOfIso {α : Fin n → ℕ} {M M' : RepSp F B0 α} (φ : RepIso (ofMat M) (ofMat M')) :
    GLα F α := fun i =>
  ⟨LinearMap.toMatrix' (eL φ i), LinearMap.toMatrix' (eLs φ i),
   by rw [← LinearMap.toMatrix'_comp, eL_comp_eLs, LinearMap.toMatrix'_id],
   by rw [← LinearMap.toMatrix'_comp, eLs_comp_eL, LinearMap.toMatrix'_id]⟩

lemma glOfIso_smul {α : Fin n → ℕ} {M M' : RepSp F B0 α} (φ : RepIso (ofMat M) (ofMat M')) :
    glOfIso φ • M = M' := by
  funext p
  obtain ⟨i, j, a⟩ := p
  rw [rep_smul_apply]
  have hc : (Matrix.toLin' (M' ⟨i, j, a⟩) : (Fin (α i) → F) →ₗ[F] _) =
      eL φ j ∘ₗ Matrix.toLin' (M ⟨i, j, a⟩) ∘ₗ eLs φ i := by
    refine LinearMap.ext fun x => ?_
    have := φ.comm i j a ((φ.e i).symm x)
    simp only [LinearEquiv.apply_symm_apply] at this
    exact this
  have := congrArg LinearMap.toMatrix' hc
  rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_toLin'] at this
  rw [this, Matrix.mul_assoc]
  rfl

lemma ofMat_iso_iff {α : Fin n → ℕ} (M M' : RepSp F B0 α) :
    Nonempty (RepIso (ofMat M) (ofMat M')) ↔ ∃ g : GLα F α, g • M = M' :=
  ⟨fun ⟨φ⟩ => ⟨glOfIso φ, glOfIso_smul φ⟩, fun ⟨g, hg⟩ => hg ▸ ⟨isoOfGL g M⟩⟩

/-- Every representation is isomorphic to a matrix representation. -/
theorem exists_ofMat (V : Rep F B0) {α : Fin n → ℕ} (hα : dimN V = α) :
    ∃ M : RepSp F B0 α, Nonempty (RepIso V (ofMat M)) := by
  subst hα
  have e : ∀ i, V.V i ≃ₗ[F] (Fin (dimN V i) → F) := fun i =>
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun F).symm
  refine ⟨fun p => LinearMap.toMatrix' ((e p.2.1 : _ →ₗ[F] _) ∘ₗ V.arr p.1 p.2.1 p.2.2 ∘ₗ
    ((e p.1).symm : _ →ₗ[F] _)), ⟨⟨e, fun i j a x => ?_⟩⟩⟩
  change Matrix.toLin' (LinearMap.toMatrix' _) (e i x) = _
  rw [Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- `GL_α`-orbits on `Rep_α(F)` are the isomorphism classes of dimension `α`. -/
noncomputable def orbitEquiv (α : Fin n → ℕ) :
    MulAction.orbitRel.Quotient (GLα F α) (RepSp F B0 α) ≃ DimCl F B0 α := by
  refine Equiv.ofBijective (Quotient.lift (fun M => (⟨RepCl.mk (ofMat M), dimN_ofMat M⟩ : DimCl F B0 α))
    fun M M' h => ?_) ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h
    apply Subtype.ext
    exact (RepCl.mk_eq_iff.2 ((ofMat_iso_iff M' M).2 ⟨g, hg⟩)).symm
  · intro o o'
    induction o using Quotient.inductionOn with
    | h M =>
    induction o' using Quotient.inductionOn with
    | h M' =>
    intro h
    have h' := congrArg Subtype.val h
    obtain ⟨g, hg⟩ := (ofMat_iso_iff M M').1 (RepCl.mk_eq_iff.1 h')
    exact Quotient.sound (MulAction.mem_orbit_iff.2 ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩)
  · intro c
    obtain ⟨c, hc⟩ := c
    induction c using Quotient.inductionOn with
    | h V =>
    obtain ⟨M, ⟨φ⟩⟩ := exists_ofMat V hc
    exact ⟨Quotient.mk _ M, Subtype.ext (RepCl.mk_eq_iff.2 ⟨φ.symm⟩)⟩

instance (α : Fin n → ℕ) : Finite (DimCl F B0 α) :=
  Finite.of_equiv _ (orbitEquiv (B0 := B0) α)

instance (α : Fin n → ℕ) : Finite (IndCl F B0 α) :=
  Finite.of_injective (β := DimCl F B0 α) (fun c => ⟨c.1, c.2.1⟩)
    fun _ _ h => Subtype.ext (congrArg (fun d : DimCl F B0 α => d.1) h)

/-- Number of isomorphism classes of indecomposable representations of dimension `α` over `F`. -/
noncomputable abbrev indecCount (F : Type) [Field F] (B0 : Mat n) (α : Fin n → ℕ) : ℕ :=
  Nat.card (IndCl F B0 α)

lemma card_dimCl (α : Fin n → ℕ) (hα : α ≠ 0) :
    Nat.card (DimCl F B0 α) = Nat.card (IndCl F B0 α) + Nat.card (RestCl F B0 α) := by
  have e : DimCl F B0 α ≃ IndCl F B0 α ⊕ RestCl F B0 α :=
    (decEquiv (k := F) (B0 := B0) α).trans (splitEquiv (k := F) (B0 := B0) α hα)
  haveI : Finite (IndCl F B0 α ⊕ RestCl F B0 α) := Finite.of_equiv _ e
  haveI : Finite (RestCl F B0 α) := Finite.of_injective _
    (Sum.inr_injective : Function.Injective (Sum.inr : RestCl F B0 α → IndCl F B0 α ⊕ RestCl F B0 α))
  rw [Nat.card_congr e, Nat.card_sum]

/-- **Kac** [Kac80, §1]: over a finite field, the number of isomorphism classes of indecomposable
representations of dimension `α` depends only on the underlying graph of the quiver. -/
theorem kac_indec_orientation {B1 : Mat n} (h : ∀ i j, ucount B0 i j = ucount B1 i j)
    (α : Fin n → ℕ) : Nat.card (IndCl F B0 α) = Nat.card (IndCl F B1 α) := by
  induction hs : ∑ i, α i using Nat.strong_induction_on generalizing α with
  | _ N ih =>
  by_cases hα : α = 0
  · subst hα
    haveI := not_indCl_zero (k := F) (B0 := B0)
    haveI := not_indCl_zero (k := F) (B0 := B1)
    simp
  have e : ∀ β : Fin n → ℕ, β ≤ α → β ≠ α → IndCl F B0 β ≃ IndCl F B1 β := by
    intro β hle hne
    have hlt : ∑ i, β i < N := by
      rw [← hs]
      obtain ⟨-, i, hi⟩ := Pi.lt_def.1 (lt_of_le_of_ne hle hne)
      exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ _, hi⟩
    exact (Finite.card_eq.1 (ih _ hlt β rfl)).some
  have h0 := card_dimCl (F := F) (B0 := B0) α hα
  have h1 := card_dimCl (F := F) (B0 := B1) α hα
  have hD : Nat.card (DimCl F B0 α) = Nat.card (DimCl F B1 α) := by
    rw [← Nat.card_congr (orbitEquiv α), ← Nat.card_congr (orbitEquiv α)]
    exact kac_orbits_orientation h α
  have hR : Nat.card (RestCl F B0 α) = Nat.card (RestCl F B1 α) := Nat.card_congr (restEquiv α e)
  omega

end Mat

end QuiverMutation.KacThm
