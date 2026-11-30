import QuiverMutation.Wide.Simple
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# The regular representation `kQ` (projective generator of `Rep k B0`)

Input to Route A, Step C (`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md`, §2): the projective
generator `kQ = ⊕ᵢ Pᵢ` of the category of representations of an acyclic quiver.

* `QPath B0 s j`: paths from `s` to `j`, built by appending arrows (`nil`, `cons`). For skew upper
  labelled `B0` every arrow `l → j` has `l < j` (`lt_of_arrow`), so each `QPath B0 s j` is finite
  (`finite_qpath`).
* `regRep hskew hup`: the representation `j ↦ (Σ s, QPath B0 s j) →₀ k` (all paths ending at `j`),
  arrows act by appending.
* `homDim_regRep`: `dim Hom(kQ, N) = Σₛ dim Nₛ` (a morphism is determined by the images of the
  trivial paths, `regEval`, `regOfVec`);
* `extDim1_regRep`: `Ext¹(kQ, N) = 0` (Ringel's map `δ` is onto: a preimage is built by recursion
  along paths, `regLift`);
* `isZeroRep_of_homDim_regRep`: `Hom(kQ, N) = 0` forces `N = 0`.
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Paths -/

variable (B0) in
/-- Paths in the quiver of `B0` starting at `s`, built by appending arrows. -/
inductive QPath (s : Fin n) : Fin n → Type
  | nil : QPath s s
  | cons {l j : Fin n} : QPath s l → Fin (B0 l j).toNat → QPath s j

/-- For skew upper labelled `B0`, every arrow `l → j` has `l < j`. -/
lemma lt_of_arrow (hskew : IsSkew B0) (hup : UpperLabelled B0) {l j : Fin n}
    (a : Fin (B0 l j).toNat) : l < j := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h' | rfl
  · have h1 := hup j l h'
    have h2 := hskew j l
    have : (B0 l j).toNat = 0 := Int.toNat_of_nonpos (by omega)
    exact absurd a.2 (by omega)
  · have : B0 j j = 0 := by have := hskew j j; omega
    have : (B0 j j).toNat = 0 := by simp [this]
    exact absurd a.2 (by omega)

/-- The last arrow of a path. -/
def QPath.toOpt {s j : Fin n} : QPath B0 s j → Option (Σ l : Fin n, QPath B0 s l × Fin (B0 l j).toNat)
  | .nil => none
  | .cons p a => some ⟨_, p, a⟩

lemma QPath.toOpt_injective (s j : Fin n) : Function.Injective (QPath.toOpt (B0 := B0) (s := s) (j := j)) := by
  intro p q h
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q b => simp [QPath.toOpt] at h
  | cons p a =>
    cases q with
    | nil => simp [QPath.toOpt] at h
    | cons q b =>
      simp only [QPath.toOpt, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_heq h)
      rfl

/-- Each set of paths is finite (the quiver is acyclic). -/
theorem finite_qpath (hskew : IsSkew B0) (hup : UpperLabelled B0) (s j : Fin n) :
    Finite (QPath B0 s j) := by
  suffices h : ∀ m : ℕ, ∀ j : Fin n, j.val < m → Finite (QPath B0 s j) from h _ j j.2
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have hfin : ∀ l : Fin n, Finite (QPath B0 s l × Fin (B0 l j).toNat) := by
      intro l
      by_cases h0 : 0 < (B0 l j).toNat
      · have := ih l (by have := lt_of_arrow hskew hup (⟨0, h0⟩ : Fin (B0 l j).toNat); omega)
        infer_instance
      · have : IsEmpty (Fin (B0 l j).toNat) := ⟨fun x => absurd x.2 (by omega)⟩
        infer_instance
    exact Finite.of_injective _ (QPath.toOpt_injective s j)

/-! ### The regular representation -/

/-- The regular representation `kQ = ⊕ₛ Pₛ`: at `j`, the free space on all paths ending at `j`;
the arrow `a : l → j` appends `a`. -/
noncomputable def regRep (hskew : IsSkew B0) (hup : UpperLabelled B0) : Rep k B0 where
  V j := (Σ s : Fin n, QPath B0 s j) →₀ k
  fd j := by
    have : ∀ s, Finite (QPath B0 s j) := fun s => finite_qpath hskew hup s j
    infer_instance
  arr l j a := Finsupp.lmapDomain k k fun q => ⟨q.1, QPath.cons q.2 a⟩

variable (hskew : IsSkew B0) (hup : UpperLabelled B0)

lemma regRep_arr_single (l j : Fin n) (a : Fin (B0 l j).toNat) (s : Fin n) (p : QPath B0 s l)
    (c : k) :
    (regRep (k := k) hskew hup).arr l j a (Finsupp.single ⟨s, p⟩ c) =
      Finsupp.single ⟨s, QPath.cons p a⟩ c := by
  change Finsupp.lmapDomain k k _ _ = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The vector of a trivial path. -/
noncomputable def regBasis (s : Fin n) : (regRep (k := k) hskew hup).V s :=
  Finsupp.single ⟨s, QPath.nil⟩ 1

/-- Transport of `x ∈ Nₛ` along a path. -/
def pathMap (N : Rep k B0) {s : Fin n} (x : N.V s) : {j : Fin n} → QPath B0 s j → N.V j
  | _, .nil => x
  | _, .cons p a => N.arr _ _ a (pathMap N x p)

/-- The morphism `kQ → N` sending the trivial path at `s` to `x s`. -/
noncomputable def regOfVec (N : Rep k B0) (x : ∀ s, N.V s) : HomSp (regRep (k := k) hskew hup) N :=
  ⟨fun j => Finsupp.linearCombination k fun q : Σ s, QPath B0 s j => pathMap N (x q.1) q.2,
    mem_HomSp.2 fun l j a => by
      refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
      obtain ⟨s, p⟩ := q
      change N.arr l j a (Finsupp.linearCombination k (fun q : Σ s, QPath B0 s l => pathMap N (x q.1) q.2)
          (Finsupp.single ⟨s, p⟩ 1)) =
        Finsupp.linearCombination k (fun q : Σ s, QPath B0 s j => pathMap N (x q.1) q.2)
          ((regRep (k := k) hskew hup).arr l j a (Finsupp.single ⟨s, p⟩ 1))
      rw [regRep_arr_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        one_smul, one_smul]
      rfl⟩

/-- Evaluation of a morphism `kQ → N` at the trivial paths. -/
noncomputable def regEval (N : Rep k B0) : HomSp (regRep (k := k) hskew hup) N →ₗ[k] (∀ s, N.V s) where
  toFun f s := f.1 s (regBasis hskew hup s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma regEval_regOfVec (N : Rep k B0) (x : ∀ s, N.V s) :
    regEval hskew hup N (regOfVec hskew hup N x) = x := by
  funext s
  change Finsupp.linearCombination k _ (Finsupp.single _ (1 : k)) = x s
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma apply_single_eq_pathMap (N : Rep k B0) (f : HomSp (regRep (k := k) hskew hup) N) (s : Fin n) :
    ∀ {j : Fin n} (p : QPath B0 s j), f.1 j (Finsupp.single ⟨s, p⟩ 1) =
      pathMap N (f.1 s (regBasis hskew hup s)) p
  | _, .nil => rfl
  | _, .cons p a => by
    rw [← regRep_arr_single hskew hup, ← HomSp.comm, apply_single_eq_pathMap N f s p]
    rfl

lemma regOfVec_regEval (N : Rep k B0) (f : HomSp (regRep (k := k) hskew hup) N) :
    regOfVec hskew hup N (regEval hskew hup N f) = f := by
  refine Subtype.ext (funext fun j => Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_)
  obtain ⟨s, p⟩ := q
  change Finsupp.linearCombination k _ (Finsupp.single _ (1 : k)) = f.1 j (Finsupp.single _ 1)
  rw [Finsupp.linearCombination_single, one_smul, apply_single_eq_pathMap hskew hup N f s p]
  rfl

/-- `Hom(kQ, N) ≅ ⊕ₛ Nₛ`. -/
noncomputable def regHomEquiv (N : Rep k B0) : HomSp (regRep (k := k) hskew hup) N ≃ₗ[k] (∀ s, N.V s) :=
  { regEval hskew hup N with
    invFun := regOfVec hskew hup N
    left_inv := regOfVec_regEval hskew hup N
    right_inv := regEval_regOfVec hskew hup N }

theorem homDim_regRep (N : Rep k B0) :
    homDim (regRep (k := k) hskew hup) N = ∑ s, finrank k (N.V s) := by
  rw [homDim, (regHomEquiv hskew hup N).finrank_eq, Module.finrank_pi_fintype]

/-- `Hom(kQ, N) = 0` forces `N = 0`. -/
theorem isZeroRep_of_homDim_regRep {N : Rep k B0} (h : homDim (regRep (k := k) hskew hup) N = 0) :
    IsZeroRep N := by
  rw [isZeroRep_iff_tdim, Rep.tdim, ← homDim_regRep hskew hup N, h]

/-! ### `kQ` is projective -/

/-- The recursive preimage under `δ` of `h ∈ C1(kQ, N)`, on paths. -/
noncomputable def regLift (N : Rep k B0) (h : C1 (regRep (k := k) hskew hup) N) {s : Fin n} :
    {j : Fin n} → QPath B0 s j → N.V j
  | _, .nil => 0
  | _, .cons (l := l) (j := j) p a =>
    N.arr l j a (regLift N h p) - h ⟨l, j, a⟩ (Finsupp.single ⟨s, p⟩ 1)

/-- Ringel's map `δ : C0(kQ, N) → C1(kQ, N)` is onto. -/
theorem delta_regRep_surjective (N : Rep k B0) :
    Function.Surjective (delta (regRep (k := k) hskew hup) N) := by
  intro h
  refine ⟨fun j => Finsupp.linearCombination k fun q : Σ s, QPath B0 s j => regLift hskew hup N h q.2,
    funext fun p => ?_⟩
  obtain ⟨l, j, a⟩ := p
  refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
  obtain ⟨s, p⟩ := q
  change N.arr l j a (Finsupp.linearCombination k
      (fun q : Σ s, QPath B0 s l => regLift hskew hup N h q.2) (Finsupp.single ⟨s, p⟩ 1)) -
    Finsupp.linearCombination k (fun q : Σ s, QPath B0 s j => regLift hskew hup N h q.2)
      ((regRep (k := k) hskew hup).arr l j a (Finsupp.single ⟨s, p⟩ 1)) =
    h ⟨l, j, a⟩ (Finsupp.single ⟨s, p⟩ 1)
  rw [regRep_arr_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul]
  change N.arr l j a (regLift hskew hup N h p) -
    (N.arr l j a (regLift hskew hup N h p) - h ⟨l, j, a⟩ (Finsupp.single ⟨s, p⟩ 1)) = _
  abel

/-- **`kQ` is projective**: `Ext¹(kQ, N) = 0`. -/
theorem extDim1_regRep (N : Rep k B0) : extDim1 (regRep (k := k) hskew hup) N = 0 := by
  rw [extDim1_eq_zero_iff]
  intro e
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  obtain ⟨f, rfl⟩ := delta_regRep_surjective hskew hup N h
  exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ f)

end QuiverMutation.ST
