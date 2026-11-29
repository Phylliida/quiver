import QuiverMutation.Affine.Complete4

/-!
# Completeness: components of `P`

`compOf A Γ P i` is the connected component of `i` in the graph of nonzero pairings on `P`
(`mem_compOf_iff`): it is closed (`compOf_closed`), components are equal or disjoint, and the component
matrix is connected (`conn_compM`).
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} {S : Finset (Fin n)} {y : Fin n}

/-- Adjacency within `P`. -/
def AdjP (Γ : Fin n → Vec n) (P : Finset (Fin n)) (a b : Fin n) : Prop := a ∈ P ∧ b ∈ P ∧ bil A (Γ a) (Γ b) ≠ 0

/-- The closure step of `compOf`. -/
def cstep (Γ : Fin n → Vec n) (P C : Finset (Fin n)) : Finset (Fin n) :=
  C ∪ P.filter fun τ => ∃ σ ∈ C, bil A (Γ σ) (Γ τ) ≠ 0

lemma compOf_eq (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) :
    compOf A Γ P i = nodesOf ((cstep A Γ P)^[n] (if i ∈ P then {i} else ∅)) := rfl

lemma iter_sub (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) (hi : i ∈ P) :
    ∀ k, (cstep A Γ P)^[k] {i} ⊆ P := by
  intro k
  induction k with
  | zero => simpa using hi
  | succ k ih => rw [Function.iterate_succ_apply']; exact Finset.union_subset ih (Finset.filter_subset _ _)

lemma iter_reach (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) (hi : i ∈ P) :
    ∀ k σ, σ ∈ (cstep A Γ P)^[k] {i} → Relation.ReflTransGen (AdjP A Γ P) i σ := by
  intro k
  induction k with
  | zero => intro σ h; simp at h; subst h; exact .refl
  | succ k ih =>
    intro σ h
    rw [Function.iterate_succ_apply'] at h
    rcases Finset.mem_union.1 h with h | h
    · exact ih σ h
    · obtain ⟨hσP, τ, hτ, hne⟩ := Finset.mem_filter.1 h
      exact (ih τ hτ).tail ⟨iter_sub A Γ P i hi k hτ, hσP, hne⟩

lemma iter_closed (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) (hi : i ∈ P) :
    ∀ σ ∈ (cstep A Γ P)^[n] {i}, ∀ τ ∈ P, bil A (Γ σ) (Γ τ) ≠ 0 → τ ∈ (cstep A Γ P)^[n] {i} := by
  set R : ℕ → Finset (Fin n) := fun k => (cstep A Γ P)^[k] {i} with hR
  have hsucc : ∀ k, R (k + 1) = cstep A Γ P (R k) := fun k => by
    simp only [hR]; rw [Function.iterate_succ_apply']
  have hmono : ∀ k, R k ⊆ R (k + 1) := fun k => by rw [hsucc]; exact Finset.subset_union_left
  have hclosedk : ∀ k, R (k + 1) = R k → ∀ σ ∈ R k, ∀ τ ∈ P, bil A (Γ σ) (Γ τ) ≠ 0 → τ ∈ R k := by
    intro k hk σ hσ τ hτ hne
    rw [← hk, hsucc]
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hτ, σ, hσ, hne⟩)
  have hclaim : ∀ k, (∀ σ ∈ R k, ∀ τ ∈ P, bil A (Γ σ) (Γ τ) ≠ 0 → τ ∈ R k) ∨ k + 1 ≤ (R k).card := by
    intro k
    induction k with
    | zero => right; simp [hR]
    | succ k ih =>
      by_cases he : R (k + 1) = R k
      · left; rw [he]; exact hclosedk k he
      · rcases ih with h | h
        · exfalso; apply he
          apply Finset.Subset.antisymm _ (hmono k)
          intro τ hτ
          rw [hsucc] at hτ
          rcases Finset.mem_union.1 hτ with h' | h'
          · exact h'
          · obtain ⟨hτP, σ, hσ, hne⟩ := Finset.mem_filter.1 h'
            exact h σ hσ τ hτP hne
        · right
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmono k, Ne.symm he⟩)
          omega
  rcases hclaim n with h | h
  · exact h
  · have := Finset.card_le_univ (R n); simp at this; omega

lemma mem_compOf {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i σ : Fin n} (hi : i ∈ P) :
    σ ∈ compOf A Γ P i ↔ σ ∈ (cstep A Γ P)^[n] {i} := by
  rw [compOf_eq, mem_nodesOf, if_pos hi]

/-- **Components.** For `i ∈ P` and a symmetric pairing, `σ ∈ compOf i` iff `σ` is reachable from `i`. -/
lemma mem_compOf_iff {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i σ : Fin n} (hi : i ∈ P) :
    σ ∈ compOf A Γ P i ↔ Relation.ReflTransGen (AdjP A Γ P) i σ := by
  rw [mem_compOf A hi]
  constructor
  · exact iter_reach A Γ P i hi n σ
  · intro h
    induction h with
    | refl =>
      have : ∀ k, i ∈ (cstep A Γ P)^[k] {i} := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply']; exact Finset.mem_union_left _ ih
      exact this n
    | tail _ hbc ih => exact iter_closed A Γ P i hi _ ih _ hbc.2.1 hbc.2.2

lemma adjP_symm {Γ : Fin n → Vec n} {P : Finset (Fin n)}
    (hsymm : ∀ σ ∈ P, ∀ τ ∈ P, bil A (Γ σ) (Γ τ) = bil A (Γ τ) (Γ σ)) : Symmetric (AdjP A Γ P) :=
  fun a b h => ⟨h.2.1, h.1, by rw [hsymm b h.2.1 a h.1]; exact h.2.2⟩

lemma nodup_compOf (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : (compOf A Γ P i).Nodup :=
  (List.nodup_finRange n).filter _

lemma compOf_sub' (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) (hi : i ∈ P) {σ : Fin n}
    (hσ : σ ∈ compOf A Γ P i) : σ ∈ P := by
  rw [mem_compOf A hi] at hσ; exact iter_sub A Γ P i hi n hσ

/-- **The component matrix is connected.** -/
lemma conn_compM {Γ : Fin n → Vec n} {P : Finset (Fin n)}
    (hsymm : ∀ σ ∈ P, ∀ τ ∈ P, bil A (Γ σ) (Γ τ) = bil A (Γ τ) (Γ σ)) {i : Fin n} (hi : i ∈ P) :
    Conn (compM A Γ (compOf A Γ P i)) := by
  set cs := compOf A Γ P i
  have hsy := adjP_symm A hsymm
  intro a b
  have ha : Relation.ReflTransGen (AdjP A Γ P) i (cs.get a) := (mem_compOf_iff A hi).1 (List.get_mem _ _)
  have hb : Relation.ReflTransGen (AdjP A Γ P) i (cs.get b) := (mem_compOf_iff A hi).1 (List.get_mem _ _)
  have hab : Relation.ReflTransGen (AdjP A Γ P) (cs.get a) (cs.get b) :=
    (Relation.ReflTransGen.symmetric hsy ha).trans hb
  have key : ∀ τ, Relation.ReflTransGen (AdjP A Γ P) (cs.get a) τ → ∀ c : Fin cs.length, cs.get c = τ →
      Relation.ReflTransGen (fun a b => compM A Γ cs a b ≠ 0) a c := by
    intro τ h
    induction h with
    | refl =>
      intro c hc
      have : c = a := (List.Nodup.get_inj_iff (nodup_compOf A Γ P i)).1 hc
      subst this; exact .refl
    | @tail τ' τ hp hτ ih =>
      intro c hc
      have hτ'm : τ' ∈ cs := (mem_compOf_iff A hi).2 (ha.trans hp)
      obtain ⟨c', hc'⟩ := List.get_of_mem hτ'm
      refine (ih c' hc').tail ?_
      simp only [compM, hc, hc']
      rw [hsymm τ hτ.2.1 τ' hτ.1]; exact hτ.2.2
  exact key _ hab b rfl

lemma compOf_congr {Γ Γ' : Fin n → Vec n} {P : Finset (Fin n)} (h : ∀ σ ∈ P, Γ' σ = Γ σ) (i : Fin n) :
    compOf A Γ' P i = compOf A Γ P i := by
  rw [compOf_eq, compOf_eq]
  congr 1
  have hstep : ∀ C : Finset (Fin n), C ⊆ P → cstep A Γ' P C = cstep A Γ P C := by
    intro C hC
    unfold cstep
    congr 1
    refine Finset.filter_congr fun τ hτ => ?_
    constructor
    · rintro ⟨σ, hσ, hne⟩; exact ⟨σ, hσ, by rwa [← h σ (hC hσ), ← h τ hτ]⟩
    · rintro ⟨σ, hσ, hne⟩; exact ⟨σ, hσ, by rwa [h σ (hC hσ), h τ hτ]⟩
  have hsub : ∀ k, (cstep A Γ P)^[k] (if i ∈ P then {i} else ∅) ⊆ P := by
    intro k
    induction k with
    | zero => simp only [Function.iterate_zero, id]; split_ifs with hi
              · exact Finset.singleton_subset_iff.2 hi
              · exact Finset.empty_subset _
    | succ k ih => rw [Function.iterate_succ_apply']; exact Finset.union_subset ih (Finset.filter_subset _ _)
  have : ∀ k, (cstep A Γ' P)^[k] (if i ∈ P then {i} else ∅) = (cstep A Γ P)^[k] (if i ∈ P then {i} else ∅) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep _ (hsub k)]
  exact this n

end Affine

end QuiverMutation
