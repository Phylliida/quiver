import QuiverMutation.ST.SubRep
import QuiverMutation.FiniteType.Basic

/-!
# Quivers, indecomposable representations, finite representation type (GAB)

A finite quiver with vertex set `Fin n` is encoded by its arrow-count matrix `B0 : Mat n`: there are
`(B0 i j).toNat` arrows `i → j`. Every finite quiver (loops, oriented cycles, multiple arrows) is of this form
up to isomorphism, and `ST.Rep k B0` is the category of its finite-dimensional representations over a field
`k` (`ST/Rep.lean`; that file never assumes `B0` skew except for the Euler formula `euler`).

* `Rep.sum`: direct sums; `IsIndec V`: `V ≠ 0` and every decomposition `V ≅ X ⊕ Y` has `X = 0` or `Y = 0`
  (the literature definition); `isIndec_iff_idem`: equivalently `End V` has no idempotents but `0, 1`.
* `FiniteType k B0`: only finitely many isomorphism classes of indecomposable representations.
* `Rep.recast`: transport of representations along an equality of arrow counts.
* `ucount`, `UConnected`, `titsQ`, `IsDynkinGraph`: the underlying multigraph, its connectivity, the Tits
  form, and "the underlying graph is a simply-laced Dynkin diagram `A_m, D_m, E_6, E_7, E_8`".
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Morphisms -/

/-- Build a morphism from vertexwise linear maps commuting with the arrows. -/
def HomSp.mk' {X Y : Rep k B0} (f : ∀ i, X.V i →ₗ[k] Y.V i)
    (h : ∀ i j (a : Fin (B0 i j).toNat) x, Y.arr i j a (f i x) = f j (X.arr i j a x)) : HomSp X Y :=
  ⟨f, mem_HomSp.2 fun i j a => LinearMap.ext fun x => h i j a x⟩

@[simp] lemma HomSp.mk'_apply {X Y : Rep k B0} (f : ∀ i, X.V i →ₗ[k] Y.V i) (h) (i : Fin n) (x : X.V i) :
    (HomSp.mk' f h).1 i x = f i x := rfl

/-- The morphism underlying an isomorphism. -/
def RepIso.hom {X Y : Rep k B0} (e : RepIso X Y) : HomSp X Y :=
  HomSp.mk' (fun i => (e.e i : X.V i →ₗ[k] Y.V i)) fun i j a x => e.comm i j a x

@[simp] lemma RepIso.hom_apply {X Y : Rep k B0} (e : RepIso X Y) (i : Fin n) (x : X.V i) :
    e.hom.1 i x = e.e i x := rfl

@[simp] lemma RepIso.symm_e_apply {X Y : Rep k B0} (e : RepIso X Y) (i : Fin n) (y : Y.V i) :
    e.symm.e i y = (e.e i).symm y := rfl

/-- Composition of isomorphisms. -/
def RepIso.trans {X Y Z : Rep k B0} (e : RepIso X Y) (f : RepIso Y Z) : RepIso X Z where
  e i := (e.e i).trans (f.e i)
  comm i j a x := by simp only [LinearEquiv.trans_apply, f.comm, e.comm]

/-! ### Zero representations and direct sums -/

/-- `X = 0`: all vertex spaces vanish. -/
def Rep.IsZero (X : Rep k B0) : Prop := X.dimv = 0

lemma Rep.isZero_iff (X : Rep k B0) : X.IsZero ↔ ∀ i, Subsingleton (X.V i) := by
  unfold Rep.IsZero Rep.dimv
  constructor
  · intro h i
    have := congrFun h i
    simp only [Pi.zero_apply, Nat.cast_eq_zero] at this
    exact Module.finrank_zero_iff.1 this
  · intro h
    funext i
    simp

lemma Rep.IsZero.eq_zero {X : Rep k B0} (h : X.IsZero) (i : Fin n) (x : X.V i) : x = 0 :=
  haveI := (X.isZero_iff.1 h) i
  Subsingleton.elim _ _

/-- The direct sum `X ⊕ Y`. -/
def Rep.sum (X Y : Rep k B0) : Rep k B0 where
  V i := X.V i × Y.V i
  arr i j a := LinearMap.prodMap (X.arr i j a) (Y.arr i j a)

lemma Rep.dimv_sum (X Y : Rep k B0) : (X.sum Y).dimv = X.dimv + Y.dimv := by
  funext i
  simp only [Rep.dimv, Pi.add_apply]
  change ((finrank k (X.V i × Y.V i) : ℕ) : ℤ) = _
  rw [Module.finrank_prod]
  push_cast; rfl

end QuiverMutation.ST

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-- **Indecomposable** representation: nonzero, and not isomorphic to a direct sum of two nonzero
representations. -/
def IsIndec (V : Rep k B0) : Prop :=
  ¬ V.IsZero ∧ ∀ X Y : Rep k B0, RepIso V (X.sum Y) → X.IsZero ∨ Y.IsZero

/-- The only idempotent endomorphisms are `0` and `1`. -/
def IdemTriv (V : Rep k B0) : Prop :=
  ∀ e : HomSp V V, HomSp.comp e e = e → e = 0 ∨ e = HomSp.id V

section Idem

variable {V : Rep k B0} (e : HomSp V V)

lemma idem_apply (he : HomSp.comp e e = e) (i : Fin n) (x : V.V i) : e.1 i (e.1 i x) = e.1 i x := by
  have := congrArg (fun f : HomSp V V => f.1 i x) he
  simpa using this

/-- `V ≅ im e ⊕ ker e` for an idempotent `e`. -/
def idemSplit (he : HomSp.comp e e = e) : RepIso V ((imRep e).sum (kerRep e)) where
  e i :=
    { toFun := fun x => (⟨e.1 i x, LinearMap.mem_range_self _ x⟩,
        ⟨x - e.1 i x, by rw [LinearMap.mem_ker, map_sub, idem_apply e he, sub_self]⟩)
      invFun := fun p => (p.1 : V.V i) + (p.2 : V.V i)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_add _ _ _
        · change (x + y) - e.1 i (x + y) = (x - e.1 i x) + (y - e.1 i y)
          rw [map_add]; abel
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_smul _ _ _
        · change c • x - e.1 i (c • x) = c • (x - e.1 i x)
          rw [map_smul, smul_sub]
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨⟨_, y, rfl⟩, ⟨z, hz⟩⟩ := p
        rw [LinearMap.mem_ker] at hz
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [idem_apply e he, hz]
        · simp [idem_apply e he, hz] }
  comm i j a x := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact HomSp.comm e i j a x
    · change V.arr i j a (x - e.1 i x) = V.arr i j a x - e.1 j (V.arr i j a x)
      rw [map_sub, HomSp.comm]

end Idem

/-- The projection `X ⊕ Y → X ⊕ Y` onto `X`. -/
def projFst (X Y : Rep k B0) : HomSp (X.sum Y) (X.sum Y) :=
  HomSp.mk' (fun i => LinearMap.prodMap LinearMap.id 0) fun i j a x => by
    obtain ⟨x1, x2⟩ := x
    change (X.arr i j a x1, Y.arr i j a 0) = (X.arr i j a x1, 0)
    rw [map_zero]

/-- **Indecomposable = only trivial idempotents** (for nonzero `V`). -/
theorem isIndec_iff_idem (V : Rep k B0) : IsIndec V ↔ ¬ V.IsZero ∧ IdemTriv V := by
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨h0, fun e he => ?_⟩
    rcases hs _ _ (idemSplit e he) with h | h
    · left
      refine HomSp.ext' fun i x => ?_
      have := h.eq_zero i ⟨e.1 i x, LinearMap.mem_range_self _ x⟩
      simpa using congrArg Subtype.val this
    · right
      refine HomSp.ext' fun i x => ?_
      have := h.eq_zero i ⟨x - e.1 i x, by rw [LinearMap.mem_ker, map_sub, idem_apply e he, sub_self]⟩
      have h2 : x - e.1 i x = 0 := congrArg Subtype.val this
      change e.1 i x = x
      exact (sub_eq_zero.1 h2).symm
  · rintro ⟨h0, ht⟩
    refine ⟨h0, fun X Y φ => ?_⟩
    let p := projFst X Y
    let e : HomSp V V := HomSp.comp φ.symm.hom (HomSp.comp p φ.hom)
    have he : HomSp.comp e e = e := HomSp.ext' fun i x => by
      simp only [e, p, projFst, HomSp.comp_apply, LinearMap.comp_apply, RepIso.hom_apply,
        HomSp.mk'_apply, RepIso.symm_e_apply, LinearEquiv.apply_symm_apply]
      try congr 1
    rcases ht e he with h | h
    · left
      refine (X.isZero_iff).2 fun i => ⟨fun a b => ?_⟩
      have key : ∀ x : X.V i, x = 0 := fun x => by
        have := congrArg (fun f : HomSp V V => φ.e i (f.1 i ((φ.e i).symm (x, 0)))) h
        simp only [e, p, projFst, HomSp.comp_apply, LinearMap.comp_apply, RepIso.hom_apply,
          HomSp.mk'_apply, HomSp.zero_apply, map_zero, RepIso.symm_e_apply,
          LinearEquiv.apply_symm_apply] at this
        exact congrArg Prod.fst this
      rw [key a, key b]
    · right
      refine (Y.isZero_iff).2 fun i => ⟨fun a b => ?_⟩
      have key : ∀ y : Y.V i, y = 0 := fun y => by
        have := congrArg (fun f : HomSp V V => φ.e i (f.1 i ((φ.e i).symm (0, y)))) h
        simp only [e, p, projFst, HomSp.comp_apply, LinearMap.comp_apply, RepIso.hom_apply,
          HomSp.mk'_apply, HomSp.id_apply, LinearMap.id_apply, RepIso.symm_e_apply,
          LinearEquiv.apply_symm_apply] at this
        exact (congrArg Prod.snd this).symm
      rw [key a, key b]

lemma IsIndec.not_isZero {V : Rep k B0} (h : IsIndec V) : ¬ V.IsZero := h.1

lemma IsIndec.idem {V : Rep k B0} (h : IsIndec V) : IdemTriv V := ((isIndec_iff_idem V).1 h).2

lemma isIndec_of_idem {V : Rep k B0} (h0 : ¬ V.IsZero) (h : IdemTriv V) : IsIndec V :=
  (isIndec_iff_idem V).2 ⟨h0, h⟩

/-- Indecomposability is invariant under isomorphism. -/
lemma IsIndec.of_iso {V W : Rep k B0} (h : IsIndec V) (φ : RepIso V W) : IsIndec W := by
  refine isIndec_of_idem (fun hW => h.1 ?_) fun e he => ?_
  · unfold Rep.IsZero at hW ⊢; rw [φ.dimv_eq, hW]
  · let e' : HomSp V V := HomSp.comp φ.symm.hom (HomSp.comp e φ.hom)
    have he' : HomSp.comp e' e' = e' := HomSp.ext' fun i x => by
      simp only [e', HomSp.comp_apply, LinearMap.comp_apply, RepIso.hom_apply,
        RepIso.symm_e_apply, LinearEquiv.apply_symm_apply]
      exact congrArg _ (idem_apply e he i _)
    rcases h.idem e' he' with h' | h'
    · left
      refine HomSp.ext' fun i y => ?_
      have := congrArg (fun f : HomSp V V => φ.e i (f.1 i ((φ.e i).symm y))) h'
      simpa only [e', HomSp.comp_apply, LinearMap.comp_apply, RepIso.hom_apply, HomSp.zero_apply,
        map_zero, RepIso.symm_e_apply, LinearEquiv.apply_symm_apply] using this
    · right
      refine HomSp.ext' fun i y => ?_
      have := congrArg (fun f : HomSp V V => φ.e i (f.1 i ((φ.e i).symm y))) h'
      simpa only [e', HomSp.comp_apply, LinearMap.comp_apply, RepIso.hom_apply, HomSp.id_apply,
        LinearMap.id_apply, RepIso.symm_e_apply, LinearEquiv.apply_symm_apply] using this

/-! ### Finite representation type -/

/-- **Finite representation type**: only finitely many isomorphism classes of indecomposable
finite-dimensional representations. -/
def FiniteType (k : Type) [Field k] (B0 : Mat n) : Prop :=
  ∃ (N : ℕ) (L : Fin N → Rep k B0), ∀ V : Rep k B0, IsIndec V → ∃ i, Nonempty (RepIso V (L i))

/-- A sequence of indecomposables with pairwise distinct dimension vectors rules out finite type. -/
theorem not_finiteType_of_seq (W : ℕ → Rep k B0) (hW : ∀ m, IsIndec (W m))
    (hd : Function.Injective fun m => (W m).dimv) : ¬ FiniteType k B0 := by
  rintro ⟨N, L, hL⟩
  choose idx hidx using fun m => hL (W m) (hW m)
  have hinj : Function.Injective idx := fun a b hab => by
    apply hd
    obtain ⟨φa⟩ := hidx a
    obtain ⟨φb⟩ := hidx b
    change (W a).dimv = (W b).dimv
    rw [φa.dimv_eq, φb.dimv_eq, hab]
  exact not_injective_infinite_finite idx hinj

end QuiverMutation.Gabriel

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k]

/-! ### Recasting along equal arrow counts -/

section Recast

variable {B B' : Mat n} (h : ∀ i j, (B i j).toNat = (B' i j).toNat)

/-- A representation of `B` as a representation of `B'` with the same arrow counts. -/
def Rep.recast (V : Rep k B) : Rep k B' where
  V := V.V
  arr i j a := V.arr i j (Fin.cast (h i j).symm a)

@[simp] lemma Rep.recast_dimv (V : Rep k B) : (V.recast h).dimv = V.dimv := rfl

lemma Rep.recast_isZero (V : Rep k B) : (V.recast h).IsZero ↔ V.IsZero := Iff.rfl

/-- Morphisms of recast representations. -/
def HomSp.recast {V W : Rep k B} (f : HomSp V W) : HomSp (V.recast h) (W.recast h) :=
  HomSp.mk' f.1 fun i j a x => HomSp.comm f i j _ x

/-- Morphisms back. -/
def HomSp.unrecast {V W : Rep k B} (f : HomSp (V.recast h) (W.recast h)) : HomSp V W :=
  HomSp.mk' f.1 fun i j a x => by
    have := HomSp.comm f i j (Fin.cast (h i j) a) x
    simpa [Rep.recast] using this

def RepIso.recast {V W : Rep k B} (φ : RepIso V W) : RepIso (V.recast h) (W.recast h) where
  e := φ.e
  comm i j a x := φ.comm i j _ x

end Recast

end QuiverMutation.ST

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

section Recast

variable {B B' : Mat n} (h : ∀ i j, (B i j).toNat = (B' i j).toNat)

lemma IsIndec.recast {V : Rep k B} (hV : IsIndec V) : IsIndec (V.recast h) := by
  refine isIndec_of_idem hV.1 fun e he => ?_
  have he' : HomSp.comp (HomSp.unrecast h e) (HomSp.unrecast h e) = HomSp.unrecast h e :=
    HomSp.ext' fun i x => idem_apply e he i x
  rcases hV.idem _ he' with h' | h'
  · left; exact HomSp.ext' fun i x => congrArg (fun f : HomSp V V => f.1 i x) h'
  · right; exact HomSp.ext' fun i x => congrArg (fun f : HomSp V V => f.1 i x) h'

end Recast

/-! ### Simple representations -/

/-- A representation with dimension vector `e_k`, at a vertex without loops, is the simple `S(k)`. -/
theorem iso_simple_of_dimv {V : Rep k B0} {v : Fin n} (hloop : (B0 v v).toNat = 0)
    (hd : V.dimv = simple v) : Nonempty (RepIso V (simpleRep v)) := by
  have hfr : ∀ j, finrank k (V.V j) = finrank k ((simpleRep (k := k) (B0 := B0) v).V j) := fun j => by
    have := congrFun hd j
    rw [finrank_simpleRep]
    simp only [Rep.dimv, simple, Pi.single_apply] at this
    split_ifs at this ⊢ with hj <;> omega
  have hz : ∀ j, j ≠ v → ∀ x : V.V j, x = 0 := fun j hj x => by
    have h0 : finrank k (V.V j) = 0 := by rw [hfr, finrank_simpleRep, if_neg hj]
    haveI := Module.finrank_zero_iff.1 h0
    exact Subsingleton.elim _ _
  refine ⟨⟨fun j => LinearEquiv.ofFinrankEq _ _ (hfr j), fun i j a x => ?_⟩⟩
  simp only [simpleRep_arr, LinearMap.zero_apply]
  by_cases hi : i = v
  · by_cases hj : j = v
    · subst hi; subst hj
      exact (Fin.cast hloop a).elim0
    · rw [hz j hj (V.arr i j a x), map_zero]
  · rw [hz i hi x, map_zero, map_zero]

lemma simpleRep_isIndec (v : Fin n) : IsIndec (simpleRep (k := k) (B0 := B0) v) := by
  have d1 : finrank k ((simpleRep (k := k) (B0 := B0) v).V v) = 1 := by
    rw [finrank_simpleRep, if_pos rfl]
  refine isIndec_of_idem ?_ fun e he => ?_
  · intro h
    have := congrFun h v
    rw [dimv_simpleRep] at this
    simp [simple] at this
  · have hz : ∀ j, j ≠ v → ∀ x : (simpleRep (k := k) (B0 := B0) v).V j, x = 0 := fun j hj x => by
      funext c
      exact absurd c.2 (by simp [hj])
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d1 (e.1 v)
    obtain ⟨u, hu⟩ : ∃ u : (simpleRep (k := k) (B0 := B0) v).V v, u ≠ 0 := by
      have : Nontrivial ((simpleRep (k := k) (B0 := B0) v).V v) :=
        Module.nontrivial_of_finrank_eq_succ d1
      exact exists_ne 0
    have hval : ∀ x, e.1 v x = c • x := fun x => by rw [hc]; rfl
    have hcc : c * c = c := by
      have := idem_apply e he v u
      rw [hval (e.1 v u), hval u, smul_smul] at this
      have h2 : (c * c - c) • u = 0 := by rw [sub_smul, this, sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 hu
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hcc with h0 | h1
    · left
      refine HomSp.ext' fun j x => ?_
      by_cases hj : j = v
      · subst hj; rw [hval, h0, zero_smul]; rfl
      · rw [hz j hj (e.1 j x)]; rfl
    · right
      refine HomSp.ext' fun j x => ?_
      by_cases hj : j = v
      · subst hj; rw [hval, h1, one_smul]; rfl
      · rw [hz j hj (e.1 j x), hz j hj x]; rfl

/-! ### The underlying graph, the Tits form, Dynkin diagrams -/

/-- Number of edges between `i` and `j` in the underlying multigraph (`2 × #loops` if `i = j`). -/
def ucount (B0 : Mat n) (i j : Fin n) : ℕ := (B0 i j).toNat + (B0 j i).toNat

/-- The underlying graph is connected. -/
def UConnected (B0 : Mat n) : Prop := ∀ i j, Relation.ReflTransGen (fun a b => ucount B0 a b ≠ 0) i j

/-- The Tits form `q(x) = Σ xᵢ² − Σ_{arrows i → j} xᵢ xⱼ`. -/
def titsQ (B0 : Mat n) (x : Vec n) : ℤ := ∑ i, x i * x i - ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * (x i * x j)

/-- Positive roots of the Tits form: nonnegative integer vectors with `q(x) = 1`. -/
def IsPosRoot (B0 : Mat n) (x : Vec n) : Prop := (∀ i, 0 ≤ x i) ∧ titsQ B0 x = 1

/-- The underlying graph of `B0` is the simply-laced Dynkin diagram `X_n` (one of `A_n` (`n ≥ 1`),
`D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`), up to relabelling the vertices. -/
def IsDynkinGraph (B0 : Mat n) : Prop :=
  ∃ X : FiniteType.DynkinFamily, X.Valid n ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, ucount B0 (σ i) (σ j) = (X.quiver n i j).natAbs

end QuiverMutation.Gabriel
