import QuiverMutation.QP.Subst

/-!
# The `𝔪`-adic closure (DWZ I, (2.4))

`cl U = ⋂ₙ (U + 𝔪ⁿ)`, defined explicitly (no topology library). Closures of submodules and two-sided ideals,
images under continuous linear maps, convergent sums.
-/

namespace QuiverMutation.QP

open Finset Quiv

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace CPA

variable {Q Q' : Quiv V}

/-- The closure `⋂ₙ (U + 𝔪ⁿ)` of a subset [DWZ, (2.4)]. -/
def cl (U : Set (CPA Q k)) : Set (CPA Q k) := {f | ∀ n, ∃ u ∈ U, f - u ∈ (M n : Submodule k (CPA Q k))}

lemma subset_cl (U : Set (CPA Q k)) : U ⊆ cl U := fun f hf n => ⟨f, hf, by simp⟩

lemma cl_mono {U U' : Set (CPA Q k)} (h : U ⊆ U') : cl U ⊆ cl U' := fun f hf n => by
  obtain ⟨u, hu, h'⟩ := hf n; exact ⟨u, h hu, h'⟩

lemma cl_cl (U : Set (CPA Q k)) : cl (cl U) = cl U := by
  refine Set.Subset.antisymm (fun f hf n => ?_) (subset_cl _)
  obtain ⟨u, hu, h1⟩ := hf n
  obtain ⟨v, hv, h2⟩ := hu n
  exact ⟨v, hv, by have := Submodule.add_mem _ h1 h2; simpa using this⟩

/-- `U` is closed. -/
def IsClosedSet (U : Set (CPA Q k)) : Prop := cl U ⊆ U

lemma isClosedSet_cl (U : Set (CPA Q k)) : IsClosedSet (cl U) := by rw [IsClosedSet, cl_cl]

lemma IsClosedSet.cl_eq {U : Set (CPA Q k)} (h : IsClosedSet U) : cl U = U :=
  Set.Subset.antisymm h (subset_cl U)

lemma mem_of_forall_mem_M {U : Set (CPA Q k)} (hU : IsClosedSet U) {f : CPA Q k}
    (h : ∀ n, ∃ u ∈ U, f - u ∈ (M n : Submodule k (CPA Q k))) : f ∈ U := hU h

/-- `U + 𝔪ⁿ` is closed when `U` is an additive subgroup. -/
lemma isClosedSet_add_M (U : AddSubgroup (CPA Q k)) (n : ℕ) :
    IsClosedSet {f | ∃ u ∈ U, f - u ∈ (M n : Submodule k (CPA Q k))} := by
  intro f hf
  obtain ⟨g, ⟨u, hu, hgu⟩, hfg⟩ := hf n
  exact ⟨u, hu, by have := Submodule.add_mem _ hfg hgu; simpa using this⟩

/-- The closure of a submodule. -/
def clSub (S : Submodule k (CPA Q k)) : Submodule k (CPA Q k) where
  carrier := cl S
  add_mem' {f g} hf hg n := by
    obtain ⟨u, hu, h1⟩ := hf n
    obtain ⟨v, hv, h2⟩ := hg n
    exact ⟨u + v, S.add_mem hu hv, by have := Submodule.add_mem _ h1 h2; rw [← sub_add_sub_comm]; exact this⟩
  zero_mem' := subset_cl _ S.zero_mem
  smul_mem' c f hf n := by
    obtain ⟨u, hu, h1⟩ := hf n
    exact ⟨c • u, S.smul_mem c hu, by rw [← smul_sub]; exact Submodule.smul_mem _ c h1⟩

@[simp] lemma mem_clSub {S : Submodule k (CPA Q k)} {f : CPA Q k} : f ∈ clSub S ↔ f ∈ cl (S : Set (CPA Q k)) :=
  Iff.rfl

/-- The closure of a two-sided ideal is a two-sided ideal. -/
def clIdeal (I : TwoSidedIdeal (CPA Q k)) : TwoSidedIdeal (CPA Q k) :=
  TwoSidedIdeal.mk' (cl (I : Set (CPA Q k))) (subset_cl _ I.zero_mem)
    (fun {f g} hf hg n => by
      obtain ⟨u, hu, h1⟩ := hf n
      obtain ⟨v, hv, h2⟩ := hg n
      exact ⟨u + v, I.add_mem hu hv, by have := Submodule.add_mem _ h1 h2; rw [← sub_add_sub_comm]; exact this⟩)
    (fun {f} hf n => by
      obtain ⟨u, hu, h1⟩ := hf n
      exact ⟨-u, I.neg_mem hu, by rw [neg_sub_neg]; have := Submodule.neg_mem _ h1; simpa using this⟩)
    (fun {g f} hf n => by
      obtain ⟨u, hu, h1⟩ := hf n
      exact ⟨g * u, I.mul_mem_left g u hu, by rw [← mul_sub]; exact mul_mem_M_left g h1⟩)
    (fun {f g} hf n => by
      obtain ⟨u, hu, h1⟩ := hf n
      exact ⟨u * g, I.mul_mem_right u g hu, by rw [← sub_mul]; exact mul_mem_M_right g h1⟩)

@[simp] lemma mem_clIdeal {I : TwoSidedIdeal (CPA Q k)} {f : CPA Q k} :
    f ∈ clIdeal I ↔ f ∈ cl (I : Set (CPA Q k)) := by
  simp [clIdeal, TwoSidedIdeal.mem_mk']

lemma le_clIdeal (I : TwoSidedIdeal (CPA Q k)) : I ≤ clIdeal I := fun f hf => by
  rw [mem_clIdeal]; exact subset_cl _ hf

lemma isClosedSet_clIdeal (I : TwoSidedIdeal (CPA Q k)) : IsClosedSet (clIdeal I : Set (CPA Q k)) := by
  intro f hf
  have : (clIdeal I : Set (CPA Q k)) = cl (I : Set (CPA Q k)) := by ext; simp
  rw [this] at hf ⊢
  exact isClosedSet_cl _ hf

/-- A continuous linear map sends `cl U` into `cl (L U)`. -/
lemma Cont.map_cl {L : CPA Q k →ₗ[k] CPA Q' k} (hL : Cont L) {U : Set (CPA Q k)} {f : CPA Q k}
    (hf : f ∈ cl U) : L f ∈ cl (L '' U) := by
  intro N
  obtain ⟨n, hn⟩ := hL N
  obtain ⟨u, hu, h⟩ := hf n
  exact ⟨L u, ⟨u, hu, rfl⟩, by rw [← map_sub]; exact hn _ h⟩

/-- A sequence of elements of a closed additive subgroup whose partial sums converge: the sum is in it. -/
lemma sumSeq_mem {U : AddSubgroup (CPA Q k)} (hU : IsClosedSet (U : Set (CPA Q k))) {f : ℕ → CPA Q k}
    (hf : ∀ n, f n ∈ (M n : Submodule k (CPA Q k))) (hfU : ∀ n, f n ∈ U) : sumSeq f ∈ U :=
  hU fun n => ⟨∑ i ∈ range n, f i, U.sum_mem fun i _ => hfU i, sumSeq_sub_mem hf n⟩

lemma limSeq_mem {U : Set (CPA Q k)} (hU : IsClosedSet U) {f : ℕ → CPA Q k}
    (hf : ∀ n, f (n + 1) - f n ∈ (M (n + 1) : Submodule k (CPA Q k))) (hfU : ∀ n, f n ∈ U) : limSeq f ∈ U :=
  hU fun n => ⟨f n, hfU n, M_anti (Nat.le_succ n) (limSeq_sub_mem hf n)⟩

/-- `𝔪ⁿ` is closed. -/
lemma isClosedSet_M (n : ℕ) : IsClosedSet ((M n : Submodule k (CPA Q k)) : Set (CPA Q k)) := by
  intro f hf
  obtain ⟨u, hu, h⟩ := hf n
  have := Submodule.add_mem _ h hu
  simpa using this

end CPA

end QuiverMutation.QP
