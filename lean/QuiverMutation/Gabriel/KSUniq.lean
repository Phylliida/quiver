import QuiverMutation.Gabriel.KrullSchmidt

/-!
# Krull–Schmidt for representations: uniqueness (GAB, S1c)

`ks_unique`: if `X₁ ⊕ ⋯ ⊕ X_a ≅ Y₁ ⊕ ⋯ ⊕ Y_b` with all `X_s`, `Y_t` indecomposable, then after a permutation of
the `Y`'s, `X_s ≅ Y_s` for all `s` (in particular `a = b`).

Ingredients: `split_iso` (a split monomorphism between indecomposables is an isomorphism), `schur`
(cancellation: `X ⊕ A ≅ Y ⊕ C` with an isomorphic `(1,1)`-block gives `A ≅ C`), and `findTop` (by locality of
`End X`, a split monomorphism `X → ⊕ Y_t` has an invertible component, which can be moved to the front).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Inclusions and projections of binary sums -/

section Bin

variable (X A : Rep k B0)

def sumInl : HomSp X (X.sum A) :=
  HomSp.mk' (fun i => LinearMap.inl k _ _) fun i j a x => by
    change (X.arr i j a x, A.arr i j a 0) = (X.arr i j a x, 0); rw [map_zero]

def sumInr : HomSp A (X.sum A) :=
  HomSp.mk' (fun i => LinearMap.inr k _ _) fun i j a x => by
    change (X.arr i j a 0, A.arr i j a x) = (0, A.arr i j a x); rw [map_zero]

def sumFst : HomSp (X.sum A) X := HomSp.mk' (fun i => LinearMap.fst k _ _) fun _ _ _ _ => rfl

def sumSnd : HomSp (X.sum A) A := HomSp.mk' (fun i => LinearMap.snd k _ _) fun _ _ _ _ => rfl

@[simp] lemma sumInl_apply (i : Fin n) (x : X.V i) : (sumInl X A).1 i x = ((x, 0) : X.V i × A.V i) := rfl
@[simp] lemma sumInr_apply (i : Fin n) (a : A.V i) : (sumInr X A).1 i a = ((0, a) : X.V i × A.V i) := rfl
@[simp] lemma sumFst_apply (i : Fin n) (p : X.V i × A.V i) : (sumFst X A).1 i p = p.1 := rfl
@[simp] lemma sumSnd_apply (i : Fin n) (p : X.V i × A.V i) : (sumSnd X A).1 i p = p.2 := rfl

lemma sum_id_eq : HomSp.id (X.sum A) =
    HomSp.comp (sumInl X A) (sumFst X A) + HomSp.comp (sumInr X A) (sumSnd X A) :=
  HomSp.ext' fun i p => by
    obtain ⟨x, a⟩ := p
    change ((x, a) : X.V i × A.V i) = (x, 0) + (0, a)
    simp

end Bin

/-! ### Split monomorphisms between indecomposables -/

/-- **A split monomorphism between indecomposables is an isomorphism.** -/
theorem split_iso {X Y : Rep k B0} (hX : IsIndec X) (hY : IsIndec Y) (α : HomSp X Y) (β : HomSp Y X)
    (hu : HomSp.IsInv (HomSp.comp β α)) (i : Fin n) : Function.Bijective (α.1 i) := by
  set u := HomSp.comp β α
  let e : HomSp Y Y := HomSp.comp α (HomSp.comp (HomSp.inv hu) β)
  have he : HomSp.comp e e = e := by
    simp only [e, HomSp.comp_assoc]
    rw [← HomSp.comp_assoc β α, show HomSp.comp β α = u from rfl, ← HomSp.comp_assoc (HomSp.inv hu) u,
      HomSp.inv_comp, HomSp.id_comp]
  have hleft : HomSp.comp (HomSp.comp (HomSp.inv hu) β) α = HomSp.id X := by
    rw [HomSp.comp_assoc, show HomSp.comp β α = u from rfl, HomSp.inv_comp]
  rcases hY.idem e he with h0 | h1
  · exfalso
    apply hX.1
    have : HomSp.comp (HomSp.comp (HomSp.inv hu) β) (HomSp.comp e α) = HomSp.id X := by
      have h' : HomSp.comp e α = HomSp.comp α (HomSp.comp (HomSp.comp (HomSp.inv hu) β) α) := by
        simp only [e, HomSp.comp_assoc]
      rw [h', ← HomSp.comp_assoc, hleft]; rfl
    rw [h0, HomSp.zero_comp, HomSp.comp_zero] at this
    refine (Rep.isZero_iff X).2 fun j => ⟨fun a b => ?_⟩
    have ha := congrArg (fun F : HomSp X X => F.1 j a) this
    have hb := congrArg (fun F : HomSp X X => F.1 j b) this
    simp only [HomSp.zero_apply, HomSp.id_apply, LinearMap.id_apply] at ha hb
    rw [← ha, ← hb]
  · refine ⟨fun a b hab => ?_, fun y => ⟨(HomSp.comp (HomSp.inv hu) β).1 i y, ?_⟩⟩
    · have ha := congrArg (fun F : HomSp X X => F.1 i a) hleft
      have hb := congrArg (fun F : HomSp X X => F.1 i b) hleft
      simp only [HomSp.comp_apply, LinearMap.comp_apply, HomSp.id_apply, LinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    · have := congrArg (fun F : HomSp Y Y => F.1 i y) h1
      simpa [e] using this

/-! ### Cancellation -/

/-- **Cancellation** (Schur complement): if `X ⊕ A ≅ Y ⊕ C` with `(1,1)`-block `X → Y` bijective at every vertex,
then `A ≅ C`. -/
theorem schur {X A Y C : Rep k B0} (φ : RepIso (X.sum A) (Y.sum C))
    (hα : ∀ i, Function.Bijective ((HomSp.comp (sumFst Y C) (HomSp.comp φ.hom (sumInl X A))).1 i)) :
    Nonempty (RepIso A C) := by
  set α := HomSp.comp (sumFst Y C) (HomSp.comp φ.hom (sumInl X A))
  set αi : HomSp Y X := (RepIso.ofBij α hα).symm.hom
  have hαi : ∀ i y, α.1 i (αi.1 i y) = y := fun i y =>
    (LinearEquiv.ofBijective (α.1 i) (hα i)).apply_symm_apply y
  set θ : HomSp A C := HomSp.comp (sumSnd Y C) (HomSp.comp φ.hom (sumInr X A)) -
    HomSp.comp (HomSp.comp (sumSnd Y C) (HomSp.comp φ.hom (sumInl X A)))
      (HomSp.comp αi (HomSp.comp (sumFst Y C) (HomSp.comp φ.hom (sumInr X A))))
  have hdim : A.dimv = C.dimv := by
    have h1 := φ.dimv_eq
    rw [Rep.dimv_sum, Rep.dimv_sum] at h1
    have h2 : X.dimv = Y.dimv := (RepIso.ofBij α hα).dimv_eq
    rw [h2] at h1
    exact add_left_cancel h1
  have hinj : ∀ i, Function.Injective (θ.1 i) := fun i => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    set y : X.V i := αi.1 i ((φ.e i (0, a)).1) with hy
    set x : X.V i := -y with hx
    have L : ∀ z, φ.e i (z, 0) = (HomSp.comp φ.hom (sumInl X A)).1 i z := fun z => rfl
    have hΦ : φ.e i (x, a) = 0 := by
      have hsplit : φ.e i (x, a) = φ.e i (x, 0) + φ.e i (0, a) := by
        rw [← map_add]; congr 1; exact Prod.ext (add_zero x).symm (zero_add a).symm
      rw [hsplit, L x, hx, map_neg, ← L y]
      refine Prod.ext ?_ ?_
      · change -(φ.e i (y, 0)).1 + (φ.e i (0, a)).1 = 0
        have : (φ.e i (y, 0)).1 = α.1 i y := rfl
        rw [this, hy, hαi]; abel
      · change -(φ.e i (y, 0)).2 + (φ.e i (0, a)).2 = 0
        have hθ : θ.1 i a = (φ.e i (0, a)).2 - (φ.e i (y, 0)).2 := rfl
        rw [ha] at hθ
        have h2 := hθ.symm
        rw [sub_eq_zero] at h2
        rw [h2, neg_add_cancel]
    have := (φ.e i).injective (hΦ.trans (map_zero _).symm)
    exact congrArg Prod.snd this
  exact ⟨RepIso.ofBij θ (bij_of_inj_dimv θ hinj hdim)⟩

/-! ### Finding a component -/

/-- `Y ⊕ (Y' ⊕ S) ≅ Y' ⊕ (Y ⊕ S)`. -/
def RepIso.sumSwap3 (Y Y' S : Rep k B0) : RepIso (Y.sum (Y'.sum S)) (Y'.sum (Y.sum S)) where
  e i :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun p => (p.2.1, (p.1, p.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  comm _ _ _ _ := rfl

lemma isZero_of_factor_zero {X : Rep k B0} (g : HomSp X (sumList [])) (h : HomSp (sumList []) X)
    (hhg : HomSp.comp h g = HomSp.id X) : X.IsZero := by
  refine (Rep.isZero_iff X).2 fun i => ⟨fun a b => ?_⟩
  have ha := congrArg (fun F : HomSp X X => F.1 i a) hhg
  have hb := congrArg (fun F : HomSp X X => F.1 i b) hhg
  simp only [HomSp.comp_apply, LinearMap.comp_apply, HomSp.id_apply, LinearMap.id_apply] at ha hb
  have hz : g.1 i a = g.1 i b := funext fun c => c.elim0
  rw [← ha, ← hb, hz]

/-- **A split monomorphism into a direct sum has an invertible component, which can be moved to the front.** -/
theorem findTop {X : Rep k B0} (hX : IsIndec X) :
    ∀ (L' : List (Rep k B0)) (g : HomSp X (sumList L')) (h : HomSp (sumList L') X),
      HomSp.comp h g = HomSp.id X →
      ∃ (Y : Rep k B0) (R : List (Rep k B0)) (ρ : RepIso (sumList L') (Y.sum (sumList R))),
        (Y :: R).Perm L' ∧
        HomSp.IsInv (HomSp.comp (HomSp.comp h (HomSp.comp ρ.symm.hom (sumInl Y (sumList R))))
          (HomSp.comp (sumFst Y (sumList R)) (HomSp.comp ρ.hom g))) := by
  intro L'
  induction L' with
  | nil => intro g h hhg; exact absurd (isZero_of_factor_zero g h hhg) hX.1
  | cons Y R ih =>
    intro g h hhg
    have hsum : HomSp.comp (HomSp.comp h (sumInl Y (sumList R))) (HomSp.comp (sumFst Y (sumList R)) g) +
        HomSp.comp (HomSp.comp h (sumInr Y (sumList R))) (HomSp.comp (sumSnd Y (sumList R)) g) =
        HomSp.id X := by
      rw [← hhg]
      refine HomSp.ext' fun i x => ?_
      simp only [HomSp.add_apply', HomSp.comp_apply, LinearMap.comp_apply, sumFst_apply, sumSnd_apply,
        sumInl_apply, sumInr_apply]
      rw [← map_add]
      congr 1
      exact Prod.ext (add_zero _) (zero_add _)
    rcases hX.add_eq_id hsum with h1 | h2
    · refine ⟨Y, R, RepIso.refl _, List.Perm.refl _, ?_⟩
      exact h1
    · set u := HomSp.comp (HomSp.comp h (sumInr Y (sumList R))) (HomSp.comp (sumSnd Y (sumList R)) g)
      obtain ⟨Y', R', ρ', hperm, hinv⟩ := ih (HomSp.comp (sumSnd Y (sumList R)) g)
        (HomSp.comp (HomSp.inv h2) (HomSp.comp h (sumInr Y (sumList R)))) (by
          rw [HomSp.comp_assoc]; exact HomSp.inv_comp h2)
      let ρ : RepIso (sumList (Y :: R)) (Y'.sum (sumList (Y :: R'))) :=
        (RepIso.sumCongr (RepIso.refl Y) ρ').trans (RepIso.sumSwap3 Y Y' (sumList R'))
      refine ⟨Y', Y :: R', ρ, ?_, ?_⟩
      · exact (List.Perm.swap Y Y' R').trans (List.Perm.cons Y hperm)
      · have e1 : HomSp.comp ρ.symm.hom (sumInl Y' (sumList (Y :: R'))) =
            HomSp.comp (sumInr Y (sumList R)) (HomSp.comp ρ'.symm.hom (sumInl Y' (sumList R'))) :=
          HomSp.ext' fun i y => rfl
        have e2 : HomSp.comp (sumFst Y' (sumList (Y :: R'))) ρ.hom =
            HomSp.comp (sumFst Y' (sumList R')) (HomSp.comp ρ'.hom (sumSnd Y (sumList R))) :=
          HomSp.ext' fun i p => rfl
        have key : HomSp.comp (HomSp.comp h (HomSp.comp ρ.symm.hom (sumInl Y' (sumList (Y :: R')))))
            (HomSp.comp (sumFst Y' (sumList (Y :: R'))) (HomSp.comp ρ.hom g)) =
            HomSp.comp u (HomSp.comp (HomSp.comp (HomSp.comp (HomSp.inv h2) (HomSp.comp h (sumInr Y (sumList R))))
              (HomSp.comp ρ'.symm.hom (sumInl Y' (sumList R'))))
              (HomSp.comp (sumFst Y' (sumList R')) (HomSp.comp ρ'.hom (HomSp.comp (sumSnd Y (sumList R)) g)))) := by
          have hu : HomSp.comp u (HomSp.inv h2) = HomSp.id X := HomSp.comp_inv h2
          rw [← HomSp.comp_assoc (sumFst Y' (sumList (Y :: R'))), e2, e1]
          simp only [HomSp.comp_assoc]
          rw [← HomSp.comp_assoc u, hu, HomSp.id_comp]
          rfl
        rw [key]
        exact HomSp.isInv_comp h2 hinv

/-! ### Uniqueness -/

lemma sumList_isZero_iff_nil {L : List (Rep k B0)} (hL : ∀ X ∈ L, IsIndec X) :
    (sumList L).IsZero ↔ L = [] := by
  constructor
  · intro h
    cases L with
    | nil => rfl
    | cons Y R =>
      exfalso
      apply (hL Y List.mem_cons_self).1
      rw [← totDim_eq_zero_iff] at h ⊢
      change totDim (Y.sum (sumList R)) = 0 at h
      rw [totDim_sum] at h
      omega
  · rintro rfl; exact zeroRep_isZero

/-- **Krull–Schmidt, uniqueness**: decompositions into indecomposables are unique up to permutation and
isomorphism of the summands. -/
theorem ks_unique : ∀ (L L' : List (Rep k B0)), (∀ X ∈ L, IsIndec X) → (∀ Y ∈ L', IsIndec Y) →
    RepIso (sumList L) (sumList L') →
    ∃ M : List (Rep k B0), M.Perm L' ∧ List.Forall₂ (fun X Y => Nonempty (RepIso X Y)) L M := by
  intro L
  induction L with
  | nil =>
    intro L' _ hL' φ
    have h0 : (sumList L').IsZero := by
      have := zeroRep_isZero (k := k) (B0 := B0)
      unfold Rep.IsZero at this ⊢
      rw [← φ.dimv_eq]; exact this
    rw [sumList_isZero_iff_nil hL'] at h0
    subst h0
    exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
  | cons X L1 ih =>
    intro L' hL hL' φ
    have hX : IsIndec X := hL X List.mem_cons_self
    set g := HomSp.comp φ.hom (sumInl X (sumList L1))
    set h := HomSp.comp (sumFst X (sumList L1)) φ.symm.hom
    have hhg : HomSp.comp h g = HomSp.id X := HomSp.ext' fun i x => by
      change ((φ.e i).symm (φ.e i (x, 0))).1 = x
      rw [LinearEquiv.symm_apply_apply]
    obtain ⟨Y, R, ρ, hperm, hinv⟩ := findTop hX L' g h hhg
    have hY : IsIndec Y := hL' Y (hperm.subset List.mem_cons_self)
    have hR : ∀ Z ∈ R, IsIndec Z := fun Z hZ => hL' Z (hperm.subset (List.mem_cons_of_mem Y hZ))
    have hα := split_iso hX hY _ _ hinv
    have hXY : Nonempty (RepIso X Y) := ⟨RepIso.ofBij _ hα⟩
    obtain ⟨θ⟩ := schur (φ.trans ρ) hα
    obtain ⟨M1, hM1, hF⟩ := ih R (fun Z hZ => hL Z (List.mem_cons_of_mem X hZ)) hR θ
    exact ⟨Y :: M1, (List.Perm.cons Y hM1).trans hperm, List.Forall₂.cons hXY hF⟩

end QuiverMutation.Gabriel
