import QuiverMutation.SkewUG.TermS

/-!
# Components of a set of nodes (SKEWAFF)

`compS C T σ`: `|ι|` rounds of closure of `{σ}` inside `T` under nonzero entries of `C`.

* `mem_compS`: for `σ ∈ T`, `τ ∈ compS C T σ ↔ τ ∈ T ∧ σ ⟶* τ` inside `T` (reachability `ReachT`);
* `compS_closed`, `connOn_compS`, `compS_eq_of_mem` (components are equal or disjoint),
  `compS_nonadj` (distinct components are not adjacent).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-- One closure step. -/
def closeStep (C : Matrix ι ι ℤ) (T : Finset ι) (S : Finset ι) : Finset ι :=
  S ∪ T.filter fun τ => ∃ ρ ∈ S, C ρ τ ≠ 0

/-- The component of `σ` in `T`. -/
def compS (C : Matrix ι ι ℤ) (T : Finset ι) (σ : ι) : Finset ι :=
  (closeStep C T)^[Fintype.card ι] {σ}

/-- Reachability inside `T`. -/
def ReachT (C : Matrix ι ι ℤ) (T : Finset ι) (σ τ : ι) : Prop := Relation.ReflTransGen (AdjOn C T) σ τ

lemma subset_closeStep (T S : Finset ι) : S ⊆ closeStep C T S := Finset.subset_union_left

lemma iter_mono (T S : Finset ι) : ∀ a b, a ≤ b → (closeStep C T)^[a] S ⊆ (closeStep C T)^[b] S := by
  intro a b hab
  induction b with
  | zero => rw [Nat.le_zero.1 hab]
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hab) with h | h
    · exact (ih (by omega)).trans (by rw [Function.iterate_succ_apply']; exact subset_closeStep T _)
    · rw [h]

/-- The closure stabilizes after `|ι|` rounds. -/
lemma iter_stable (T S : Finset ι) (hS : S.Nonempty) :
    ∀ k, (closeStep C T)^[Fintype.card ι + k] S = (closeStep C T)^[Fintype.card ι] S := by
  set F := closeStep C T
  have hgrow : ∀ a, (F^[a] S ≠ F^[a + 1] S) → (F^[a] S).card < (F^[a + 1] S).card := by
    intro a ha
    apply Finset.card_lt_card
    rw [Function.iterate_succ_apply']
    exact Finset.ssubset_iff_subset_ne.2 ⟨subset_closeStep T _, by
      rw [Function.iterate_succ_apply'] at ha; exact ha⟩
  -- some round below `|ι|` is stable
  obtain ⟨a0, ha0, hst⟩ : ∃ a0 ≤ Fintype.card ι, F^[a0] S = F^[a0 + 1] S := by
    by_contra hc; push Not at hc
    have : ∀ a ≤ Fintype.card ι, a + 1 ≤ (F^[a] S).card := by
      intro a
      induction a with
      | zero => intro _; simpa using hS.card_pos
      | succ a ih =>
        intro ha
        have := hgrow a (hc a (by omega))
        have := ih (by omega)
        rw [Function.iterate_succ_apply'] at *
        omega
    have h1 := this (Fintype.card ι) le_rfl
    have h2 := Finset.card_le_univ (F^[Fintype.card ι] S)
    omega
  have hfix : ∀ k, F^[a0 + k] S = F^[a0] S := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' F a0, ← hst]
  intro k
  have e1 := hfix (Fintype.card ι - a0 + k)
  have e2 := hfix (Fintype.card ι - a0)
  rw [show a0 + (Fintype.card ι - a0 + k) = Fintype.card ι + k by omega] at e1
  rw [show a0 + (Fintype.card ι - a0) = Fintype.card ι by omega] at e2
  rw [e1, e2]

lemma mem_iter_reach {T : Finset ι} {σ : ι} (hσ : σ ∈ T) :
    ∀ k τ, τ ∈ (closeStep C T)^[k] {σ} → τ ∈ T ∧ ReachT C T σ τ := by
  intro k
  induction k with
  | zero =>
    intro τ hτ
    simp only [Function.iterate_zero, id, Finset.mem_singleton] at hτ
    subst hτ; exact ⟨hσ, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro τ hτ
    rw [Function.iterate_succ_apply'] at hτ
    simp only [closeStep, Finset.mem_union, Finset.mem_filter] at hτ
    rcases hτ with h | ⟨hτT, ρ, hρ, hρτ⟩
    · exact ih τ h
    · obtain ⟨hρT, hr⟩ := ih ρ hρ
      exact ⟨hτT, Relation.ReflTransGen.tail hr ⟨hρT, hτT, hρτ⟩⟩

lemma reach_mem_iter {T : Finset ι} {σ : ι} {τ : ι} (h : ReachT C T σ τ) :
    ∃ k, τ ∈ (closeStep C T)^[k] {σ} := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    simp only [closeStep, Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨hbc.2.1, _, hk, hbc.2.2⟩

/-- **Membership in a component.** -/
lemma mem_compS {T : Finset ι} {σ τ : ι} (hσ : σ ∈ T) :
    τ ∈ compS C T σ ↔ τ ∈ T ∧ ReachT C T σ τ := by
  constructor
  · exact mem_iter_reach hσ _ τ
  · rintro ⟨-, hr⟩
    obtain ⟨k, hk⟩ := reach_mem_iter hr
    unfold compS
    rcases le_or_gt k (Fintype.card ι) with hk' | hk'
    · exact iter_mono T {σ} k _ hk' hk
    · have := iter_stable (C := C) T {σ} (Finset.singleton_nonempty σ) (k - Fintype.card ι)
      rw [show Fintype.card ι + (k - Fintype.card ι) = k by omega] at this
      rw [← this]; exact hk

lemma compS_subset {T : Finset ι} {σ : ι} (hσ : σ ∈ T) : compS C T σ ⊆ T :=
  fun _ h => ((mem_compS hσ).1 h).1

lemma self_mem_compS {T : Finset ι} {σ : ι} (hσ : σ ∈ T) : σ ∈ compS C T σ :=
  (mem_compS hσ).2 ⟨hσ, Relation.ReflTransGen.refl⟩

/-- Components are closed in `T`. -/
lemma compS_closed {T : Finset ι} {σ ρ τ : ι} (hσ : σ ∈ T) (hρ : ρ ∈ compS C T σ) (hτ : τ ∈ T)
    (hρτ : C ρ τ ≠ 0) : τ ∈ compS C T σ := by
  obtain ⟨hρT, hr⟩ := (mem_compS hσ).1 hρ
  exact (mem_compS hσ).2 ⟨hτ, Relation.ReflTransGen.tail hr ⟨hρT, hτ, hρτ⟩⟩

lemma reach_lift {T : Finset ι} {σ : ι} (hσ : σ ∈ T) {τ : ι} (h : ReachT C T σ τ) :
    Relation.ReflTransGen (AdjOn C (compS C T σ)) σ τ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    rename_i b c
    have hb : b ∈ compS C T σ := (mem_compS hσ).2 ⟨hbc.1, hab⟩
    have hc : c ∈ compS C T σ := (mem_compS hσ).2 ⟨hbc.2.1, Relation.ReflTransGen.tail hab hbc⟩
    exact Relation.ReflTransGen.tail ih ⟨hb, hc, hbc.2.2⟩

/-- Components are connected. -/
lemma connOn_compS (h : SGCM C e) {T : Finset ι} {σ : ι} (hσ : σ ∈ T) : ConnOn C (compS C T σ) := by
  intro a ha b hb
  have h1 := reach_lift hσ ((mem_compS hσ).1 ha).2
  have h2 := reach_lift hσ ((mem_compS hσ).1 hb).2
  exact (rtg_symm h h1).trans h2

lemma reachT_symm (h : SGCM C e) {T : Finset ι} {a b : ι} (hab : ReachT C T a b) : ReachT C T b a :=
  rtg_symm h hab

/-- Components through a common node are equal. -/
lemma compS_eq_of_mem (h : SGCM C e) {T : Finset ι} {σ σ' : ι} (hσ : σ ∈ T) (hσ' : σ' ∈ T)
    {τ : ι} (h1 : τ ∈ compS C T σ) (h2 : τ ∈ compS C T σ') : compS C T σ = compS C T σ' := by
  obtain ⟨-, r1⟩ := (mem_compS hσ).1 h1
  obtain ⟨-, r2⟩ := (mem_compS hσ').1 h2
  have r : ReachT C T σ σ' := r1.trans (reachT_symm h r2)
  ext ρ
  rw [mem_compS hσ, mem_compS hσ']
  constructor
  · rintro ⟨hρ, hr⟩; exact ⟨hρ, (reachT_symm h r).trans hr⟩
  · rintro ⟨hρ, hr⟩; exact ⟨hρ, r.trans hr⟩

/-- A node of `T` adjacent to a component lies in it. -/
lemma compS_nonadj (h : SGCM C e) {T : Finset ι} {σ σ' : ι} (hσ : σ ∈ T) (hσ' : σ' ∈ T)
    (hne : compS C T σ ≠ compS C T σ') {ρ τ : ι} (hρ : ρ ∈ compS C T σ) (hτ : τ ∈ compS C T σ') :
    C τ ρ = 0 := by
  by_contra hc
  have hτT := compS_subset hσ' hτ
  have hρT := compS_subset hσ hρ
  have := compS_closed hσ' hτ hρT hc
  exact hne (compS_eq_of_mem h hσ hσ' hρ this)

end SkewUG

end QuiverMutation
