import QuiverMutation.DecideComp

/-!
# The decision procedure: components, then the connected case

`decideCompC D B`: compute the connected component `C` of vertex `0` (`closure`, `n` rounds of adding
neighbours), decide the connected block `subM B C` with `decideConnC D`, and recurse on the complement block
(`decideCompC_iff`). The component is closed (`closed_closure`) and its block is connected
(`isConnected_subM_closure`), so `mutationAcyclic_iff_split` and `decideConnC_iff` give correctness.
-/

namespace QuiverMutation

open Matrix Costed

variable {n : ℕ}

namespace Comp

/-- One round: add all neighbours. -/
def stepS (B : Mat n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter fun y => ∃ x ∈ S, B x y ≠ 0

/-- The connected component of `r`: `n` rounds from `{r}`. -/
def closure (B : Mat n) (r : Fin n) : Finset (Fin n) := (stepS B)^[n] {r}

lemma subset_stepS (B : Mat n) (S : Finset (Fin n)) : S ⊆ stepS B S := Finset.subset_union_left

lemma iter_mono (B : Mat n) (S : Finset (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    (stepS B)^[j] S ⊆ (stepS B)^[k] S := by
  induction k with
  | zero => rw [Nat.le_zero.1 hjk]
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hjk) with h | h
    · rw [Function.iterate_succ_apply']; exact (ih (by omega)).trans (subset_stepS _ _)
    · rw [h]

/-- After `n` rounds the closure is a fixed point. -/
lemma closure_fixed (B : Mat n) (r : Fin n) : stepS B (closure B r) = closure B r := by
  classical
  set S : ℕ → Finset (Fin n) := fun k => (stepS B)^[k] {r} with hS
  have hsucc : ∀ k, S (k + 1) = stepS B (S k) := fun k => Function.iterate_succ_apply' _ _ _
  have key : ∀ k, (∃ j ≤ k, S j = S (j + 1)) ∨ k + 1 ≤ (S k).card := by
    intro k
    induction k with
    | zero => right; simp [hS]
    | succ k ih =>
      by_cases hfix : ∃ j ≤ k + 1, S j = S (j + 1)
      · exact Or.inl hfix
      · right
        push Not at hfix
        rcases ih with ⟨j, hj, he⟩ | hc
        · exact absurd he (hfix j (by omega))
        · have hsub : S k ⊂ S (k + 1) :=
            Finset.ssubset_iff_subset_ne.2 ⟨by rw [hsucc]; exact subset_stepS _ _, hfix k (by omega)⟩
          have := Finset.card_lt_card hsub; omega
  rcases key n with ⟨j, hj, he⟩ | hc
  · have hconst : ∀ m, S (j + m) = S j := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← add_assoc, hsucc, ih, ← hsucc, ← he]
    have h1 := hconst (n - j); have h2 := hconst (n - j + 1)
    rw [show j + (n - j) = n by omega] at h1
    rw [show j + (n - j + 1) = n + 1 by omega, hsucc, h1] at h2
    show stepS B (S n) = S n
    rw [h1]; exact h2
  · have := Finset.card_le_univ (S n); simp at this; omega

lemma mem_closure_self (B : Mat n) (r : Fin n) : r ∈ closure B r :=
  iter_mono B {r} (Nat.zero_le n) (Finset.mem_singleton_self r)

lemma closure_adj {B : Mat n} {r x y : Fin n} (hx : x ∈ closure B r) (hxy : B x y ≠ 0) : y ∈ closure B r := by
  rw [← closure_fixed]
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hxy⟩)

lemma closed_closure {B : Mat n} (hB : IsSkew B) (r : Fin n) : Closed B (closure B r) := by
  intro x y hxy
  by_contra h
  by_cases hx : x ∈ closure B r
  · exact (hxy.1 hx) (closure_adj hx h)
  · have hy : y ∈ closure B r := by by_contra hy; exact hx (hxy.2 hy)
    exact hx (closure_adj hy (by rw [hB]; exact neg_ne_zero.2 h))

lemma stepS_mono (B : Mat n) {S T : Finset (Fin n)} (h : S ⊆ T) : stepS B S ⊆ stepS B T := by
  intro y hy
  rcases Finset.mem_union.1 hy with hy | hy
  · exact Finset.mem_union_left _ (h hy)
  · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, h hx, hxy⟩)

lemma iter_subset_closure (B : Mat n) (r : Fin n) (k : ℕ) : (stepS B)^[k] {r} ⊆ closure B r := by
  induction k with
  | zero => exact Finset.singleton_subset_iff.2 (mem_closure_self B r)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← closure_fixed]
    exact stepS_mono B ih

/-- The block of a component is connected. -/
lemma isConnected_subM_closure {B : Mat n} (hB : IsSkew B) (r : Fin n) :
    IsConnected (subM B (closure B r)) := by
  set C := closure B r
  obtain ⟨ar, har⟩ := exists_emb (mem_closure_self B r)
  have hsymm : Symmetric (Adj (subM B C)) := fun a b h => by
    show subM B C b a ≠ 0; rw [subM_skew hB C]; exact neg_ne_zero.2 h
  have hreach : ∀ k, ∀ y ∈ (stepS B)^[k] {r}, ∀ b, emb C b = y →
      Relation.ReflTransGen (Adj (subM B C)) ar b := by
    intro k
    induction k with
    | zero =>
      intro y hy b hb
      simp only [Function.iterate_zero, id, Finset.mem_singleton] at hy
      rw [emb_injective C (hb.trans (hy.trans har.symm))]
    | succ k ih =>
      intro y hy b hb
      rw [Function.iterate_succ_apply'] at hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ih y hy b hb
      · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 hy
        have hxC : x ∈ C := iter_subset_closure B r k hx
        obtain ⟨a, rfl⟩ := exists_emb hxC
        exact (ih _ hx a rfl).tail (by show subM B C a b ≠ 0; simp only [subM]; rw [hb]; exact hxy)
  intro a b
  have ha := hreach n _ (emb_mem C a) a rfl
  have hb := hreach n _ (emb_mem C b) b rfl
  exact (Relation.ReflTransGen.symmetric hsymm ha).trans hb

lemma length_vlist (C : Finset (Fin n)) : (vlist C).length = C.card := Finset.length_sort _

lemma length_compl_lt (B : Mat (n + 1)) : (vlist (closure B 0)ᶜ).length < n + 1 := by
  rw [length_vlist, Finset.card_compl, Fintype.card_fin]
  have := Finset.card_pos.2 ⟨0, mem_closure_self B 0⟩
  omega

/-- **The decision procedure**: the component of vertex `0` by the connected-case decider, the rest
recursively. -/
def decideCompC (D : ∀ {m : ℕ}, Mat m → Costed Bool) : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnC D (subM B (closure B 0)) >>= fun a =>
    decideCompC D _ (subM B (closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact length_compl_lt B

/-- **Correctness of the decision procedure.** -/
theorem decideCompC_iff (D : ∀ {m : ℕ}, Mat m → Costed Bool)
    (hDs : ∀ {m : ℕ} (B : Mat m), IsSkew B → (D B).val = true → MutationAcyclic B)
    (hDc : ∀ {m : ℕ} (B : Mat m), IsSkew B → CompSys B → (D B).val = true) :
    ∀ (n : ℕ) (B : Mat n), IsSkew B → ((decideCompC D n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [decideCompC, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompC]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnC_iff D hDs hDc (subM_skew hB _) (isConnected_subM_closure hB 0),
      ih _ (length_compl_lt B) _ (subM_skew hB _), mutationAcyclic_iff_split hB (closed_closure hB 0)]

lemma maxAbs_subM_le (B : Mat n) (C : Finset (Fin n)) : maxAbs (subM B C) ≤ maxAbs B :=
  Finset.sup_le fun p _ => Finset.le_sup (f := fun p : Fin n × Fin n => (B p.1 p.2).natAbs)
    (Finset.mem_univ (emb C p.1, emb C p.2))

lemma PolW'_mono {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') : PolW' m s ≤ PolW' m' s' := by
  unfold PolW'; gcongr

/-- **The cost of the decision procedure**, given a monotone bound `PD` for the finite/affine branch. -/
theorem cost_decideCompC_le (D : ∀ {m : ℕ}, Mat m → Costed Bool) (PD : ℕ → ℕ → ℕ)
    (hPD : ∀ {m : ℕ} (B : Mat m), (D B).cost ≤ PD m (Nat.size (maxAbs B)))
    (hmono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → PD m s ≤ PD m' s') :
    ∀ (n : ℕ) (B : Mat n), (decideCompC D n B).cost ≤
      n * ((n + 1) ^ 4 + PD n (Nat.size (maxAbs B)) + PolW' n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompC, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompC]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (maxAbs_subM_le B (closure B 0))
    have hsD := Nat.size_le_size (maxAbs_subM_le B (closure B 0)ᶜ)
    have hmC : (vlist (closure B 0)).length ≤ n + 1 := by
      rw [length_vlist]; simpa using Finset.card_le_univ (closure B 0)
    have hmD := length_compl_lt B
    have hconn : (decideConnC D (subM B (closure B 0))).cost ≤
        PD (n + 1) (Nat.size (maxAbs B)) + PolW' (n + 1) (Nat.size (maxAbs B)) := by
      have h1 := cost_decideConnC_le D (subM B (closure B 0))
      have e1 := hmono hmC hsC
      have e2 := PolW'_mono hmC hsC
      have h2 := hPD (subM B (closure B 0))
      have h3 := cost_decidePW'_poly (subM B (closure B 0))
      omega
    have hrec : (decideCompC D _ (subM B (closure B 0)ᶜ)).cost ≤ n * ((n + 1 + 1) ^ 4 +
        PD (n + 1) (Nat.size (maxAbs B)) + PolW' (n + 1) (Nat.size (maxAbs B))) := by
      refine (ih _ hmD _).trans ?_
      have : (vlist (closure B 0)ᶜ).length ≤ n := by omega
      gcongr
      · exact hmono (by omega) hsD
      · exact PolW'_mono (by omega) hsD
    have hK : (n + 1) * ((n + 1 + 1) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) + PolW' (n + 1) (Nat.size (maxAbs B))) =
        (n + 2) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) + PolW' (n + 1) (Nat.size (maxAbs B)) +
          n * ((n + 1 + 1) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) + PolW' (n + 1) (Nat.size (maxAbs B))) := by
      ring
    rw [hK]
    omega

end Comp

end QuiverMutation
