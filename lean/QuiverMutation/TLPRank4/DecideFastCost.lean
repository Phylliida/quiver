import QuiverMutation.TLPRank4.WalkBound
import QuiverMutation.DecideCost

/-!
# How many line positions the fast rank-four test scans (TLP4, milestone M4)

`tlpRank4FastC B o : Costed Bool` is `tlpRank4Fast` with a step counter in the tick model of
`DecideCost.lean`. **One step per tested position of a line**: a visited walk state (computed from the
previous one by one mutation, or by one jump `jumpM`, which changes `O(n)` entries by one affine
formula each) together with its path test (`O(n)` entries); the positions of the old window if a walk
ran out of fuel; the two positions of a three-vertex check and the one position of a two-vertex check.
The winding check `InLambda` (independent of the entries' size) is not counted.

* `val_tlpRank4FastC`: `(tlpRank4FastC B o).val = tlpRank4Fast B o`.
* **`cost_tlpRank4FastC_le`**: for skew-symmetric `B`,
  `(tlpRank4FastC B o).cost ≤ n² (n² (4L + 40) + 2n + 1)` with `L = log₂ (∑ |B_ij| + 1)`: polynomial in
  the bit size (for `n ≤ 4`, at most `256 (4L + 40) + 144`), while `tlpRank4Test` scans a number of
  positions linear in the entries.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ Costed

variable {n : ℕ}

/-- The walk with a step counter: one step per visited state. -/
def lwalkC (two fwd : Bool) (x y : Fin n) : ℕ → WSt n → Costed (Option (List (WSt n)))
  | 0, _ => pure none
  | F + 1, S => do
    tick 1
    if stabS fwd x y S then pure (some [S])
    else do
      let w ← lwalkC two fwd x y F (nextS two fwd x y S)
      pure (w.map (S :: ·))

lemma val_lwalkC (two fwd : Bool) (x y : Fin n) :
    ∀ F S, (lwalkC two fwd x y F S).val = lwalk two fwd x y F S
  | 0, _ => rfl
  | F + 1, S => by
    simp only [lwalkC, lwalk, val_bind, val_tick]
    split_ifs
    · rfl
    · simp only [val_bind, val_pure, val_lwalkC two fwd x y F]

lemma cost_lwalkC_le (two fwd : Bool) (x y : Fin n) :
    ∀ F S, (lwalkC two fwd x y F S).cost ≤ F
  | 0, _ => le_refl _
  | F + 1, S => by
    simp only [lwalkC, cost_bind, cost_tick]
    split_ifs
    · simp
    · simp only [cost_bind, cost_pure]
      have := cost_lwalkC_le two fwd x y F (nextS two fwd x y S)
      omega

/-- **The fast check of a line, with a step counter.** -/
def lineOKFastC (B : Mat n) (g : Fin n → Fin n → ℤ) (x y a b : Fin n) : Costed Bool :=
  if 2 ≤ B a b then do
    let w1 ← lwalkC (decide (B a b = 2)) true x y (walkFuel B x y a b) (startS B g a b)
    let w2 ← lwalkC (decide (B a b = 2)) false x y (walkFuel B x y a b) (startS B g a b)
    match w1, w2 with
    | some l1, some l2 => pure ((l1 ++ l2).all fun S => decide (PTest S.M S.G x y 0))
    | _, _ => do
      tick (2 * winN B x y a + 1)
      pure (decide (LineOK B g x y a b))
  else if B a b = 1 then do
    tick 5
    pure (decide (LineOK B g x y a b))
  else do
    tick 1
    pure (decide (LineOK B g x y a b))

lemma val_lineOKFastC (B : Mat n) (g : Fin n → Fin n → ℤ) (x y a b : Fin n) :
    (lineOKFastC B g x y a b).val = lineOKFast B g x y a b := by
  unfold lineOKFastC lineOKFast
  split_ifs with h2 h1
  · simp only [val_bind, val_lwalkC]
    rcases lwalk (decide (B a b = 2)) true x y (walkFuel B x y a b) (startS B g a b) with _ | l1 <;>
      rcases lwalk (decide (B a b = 2)) false x y (walkFuel B x y a b) (startS B g a b) with _ | l2 <;>
      rfl
  · rfl
  · rfl

lemma cost_lineOKFastC_le {B : Mat n} (hB : IsSkew B) (g : Fin n → Fin n → ℤ) {x y a b : Fin n}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    (lineOKFastC B g x y a b).cost ≤ 2 * walkFuel B x y a b := by
  unfold lineOKFastC
  split_ifs with h2 h1
  · obtain ⟨l1, e1, -⟩ := walks_some hB g hab hxa hxb hya hyb h2 true
    obtain ⟨l2, e2, -⟩ := walks_some hB g hab hxa hxb hya hyb h2 false
    have c1 := cost_lwalkC_le (decide (B a b = 2)) true x y (walkFuel B x y a b) (startS B g a b)
    have c2 := cost_lwalkC_le (decide (B a b = 2)) false x y (walkFuel B x y a b) (startS B g a b)
    have v1 := val_lwalkC (decide (B a b = 2)) true x y (walkFuel B x y a b) (startS B g a b)
    have v2 := val_lwalkC (decide (B a b = 2)) false x y (walkFuel B x y a b) (startS B g a b)
    rw [e1] at v1; rw [e2] at v2
    simp only [cost_bind, v1, v2, cost_pure]
    omega
  · simp only [cost_bind, cost_tick, cost_pure]; unfold walkFuel; omega
  · simp only [cost_bind, cost_tick, cost_pure]; unfold walkFuel; omega

/-- A test at `k` positions, run only under the condition `p`. -/
def condC (p : Prop) [Decidable p] (k : ℕ) (b : Bool) : Costed Bool :=
  if p then (do tick k; pure b) else pure true

lemma val_condC (p : Prop) [Decidable p] (k : ℕ) (b : Bool) :
    (condC p k b).val = true ↔ (p → b = true) := by
  unfold condC; split_ifs with h <;> simp [h]

lemma cost_condC_le (p : Prop) [Decidable p] (k : ℕ) (b : Bool) : (condC p k b).cost ≤ k := by
  unfold condC; split_ifs <;> simp

/-- **The fast condition for a pair, with a step counter.** -/
def finCondFastC (B : Mat n) (g : Fin n → Fin n → ℤ) (x y : Fin n) : Costed Bool := do
  let c4 ← allC (List.finRange n) fun a => allC (List.finRange n) fun b =>
    if a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ 0 ≤ B a b then lineOKFastC B g x y a b
    else pure true
  let c3 ← allC (List.finRange n) fun a =>
    condC (a ≠ x ∧ a ≠ y ∧ (∀ v, v = x ∨ v = y ∨ v = a)) 2
      (decide (PTest B g x y 0 ∧ PTest (mutate a B) (fstep B a g) x y 0))
  let c2 ← condC (∀ v : Fin n, v = x ∨ v = y) 1 (decide (PTest B g x y 0))
  pure (c4 && c3 && c2)

lemma val_finCondFastC (B : Mat n) (g : Fin n → Fin n → ℤ) (x y : Fin n) :
    (finCondFastC B g x y).val = decide (FinCondFast B g x y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [finCondFastC, val_bind, val_pure, val_allC, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, FinCondFast, val_condC, decide_eq_true_iff]
  rw [and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun a => forall_congr' fun b => ?_
    by_cases hc : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ 0 ≤ B a b
    · rw [if_pos hc, val_lineOKFastC]
      exact ⟨fun h _ _ _ _ _ _ => h, fun h => h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2⟩
    · rw [if_neg hc]
      simp only [val_pure, true_iff]
      intro h1 h2 h3 h4 h5 h6; exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hc
  · exact forall_congr' fun a => ⟨fun h h1 h2 h3 => h ⟨h1, h2, h3⟩, fun h hc => h hc.1 hc.2.1 hc.2.2⟩
  · exact Iff.rfl

/-- The size of the entries. -/
def entrySize (B : Mat n) : ℕ := ∑ p : Fin n × Fin n, (B p.1 p.2).natAbs

lemma rowSize_le {B : Mat n} {x y a b : Fin n} (hxy : x ≠ y) (hxb : x ≠ b) (hyb : y ≠ b) :
    rowSize B x y a b ≤ entrySize B := by
  let f : Fin n × Fin n → ℕ := fun p => (B p.1 p.2).natAbs
  have e : rowSize B x y a b = ∑ p ∈ ({(x, a), (b, x), (y, a), (b, y)} : Finset (Fin n × Fin n)), f p := by
    rw [Finset.sum_insert (by simp [Prod.ext_iff, hxb, hxy]),
      Finset.sum_insert (by simp [Prod.ext_iff, Ne.symm hyb, hxy]),
      Finset.sum_insert (by simp [Prod.ext_iff, hyb]), Finset.sum_singleton]
    simp only [f, rowSize]; ring
  rw [e]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma walkFuel_le {B : Mat n} {x y a b : Fin n} (hxy : x ≠ y) (hxb : x ≠ b) (hyb : y ≠ b) :
    walkFuel B x y a b ≤ 2 * Nat.log 2 (entrySize B + 1) + 20 := by
  unfold walkFuel
  have := Nat.log_mono_right (b := 2) (show rowSize B x y a b + 1 ≤ entrySize B + 1 by
    have := rowSize_le (B := B) (a := a) hxy hxb hyb; omega)
  omega

lemma cost_finCondFastC_le {B : Mat n} (hB : IsSkew B) (g : Fin n → Fin n → ℤ) {x y : Fin n}
    (hxy : x ≠ y) :
    (finCondFastC B g x y).cost ≤ n * (n * (4 * Nat.log 2 (entrySize B + 1) + 40)) + n * 2 + 1 := by
  simp only [finCondFastC, cost_bind, cost_pure]
  have c4 := cost_allC_le (List.finRange n) (fun a => allC (List.finRange n) fun b =>
    if a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ 0 ≤ B a b then lineOKFastC B g x y a b
    else pure true) (n * (4 * Nat.log 2 (entrySize B + 1) + 40)) (fun a _ => by
      have := cost_allC_le (List.finRange n) (fun b =>
        if a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ 0 ≤ B a b then lineOKFastC B g x y a b
        else pure true) (4 * Nat.log 2 (entrySize B + 1) + 40) (fun b _ => by
          dsimp only
          split_ifs with hc
          · have h1 := cost_lineOKFastC_le hB g hc.1 hc.2.1.symm hc.2.2.2.1.symm hc.2.2.1.symm
              hc.2.2.2.2.1.symm
            have h2 := walkFuel_le (B := B) (a := a) hxy hc.2.2.2.1.symm hc.2.2.2.2.1.symm
            omega
          · simp)
      rwa [List.length_finRange] at this)
  have c3 := cost_allC_le (List.finRange n) (fun a =>
    condC (a ≠ x ∧ a ≠ y ∧ (∀ v, v = x ∨ v = y ∨ v = a)) 2
      (decide (PTest B g x y 0 ∧ PTest (mutate a B) (fstep B a g) x y 0))) 2
    (fun a _ => cost_condC_le _ _ _)
  rw [List.length_finRange] at c4 c3
  have c2 := cost_condC_le (∀ v : Fin n, v = x ∨ v = y) 1 (decide (PTest B g x y 0))
  omega

/-- **The fast recognition test with a step counter.** -/
def tlpRank4FastC (B : Mat n) (o : Equiv.Perm (Fin n)) : Costed Bool := do
  let c ← allC (List.finRange n) fun i => allC (List.finRange n) fun j =>
    if i ≠ j then finCondFastC B (cutDeg o) i j else pure true
  pure (decide (InLambda B o) && c)

theorem val_tlpRank4FastC (B : Mat n) (o : Equiv.Perm (Fin n)) :
    (tlpRank4FastC B o).val = tlpRank4Fast B o := by
  rw [tlpRank4Fast, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [tlpRank4FastC, val_bind, val_pure, val_allC, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_iff]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  by_cases h : i ≠ j
  · rw [if_pos h, val_finCondFastC, decide_eq_true_iff]
    exact ⟨fun h' _ => h', fun h' => h' h⟩
  · rw [if_neg h]; simp only [val_pure, true_iff]; intro h'; exact absurd h' h

/-- **The fast test scans polynomially many positions** [P10-PROOF, "Acceleration for words on two
indices in arbitrary rank": "The estimates above give polynomial bit complexity"]: for every
skew-symmetric `B`, at most `n² (n² (4 log₂(∑ |B_ij| + 1) + 40) + 2n + 1)` line positions. -/
theorem cost_tlpRank4FastC_le {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    (tlpRank4FastC B o).cost ≤
      n * (n * (n * (n * (4 * Nat.log 2 (entrySize B + 1) + 40)) + n * 2 + 1)) := by
  simp only [tlpRank4FastC, cost_bind, cost_pure]
  have := cost_allC_le (List.finRange n) (fun i => allC (List.finRange n) fun j =>
    if i ≠ j then finCondFastC B (cutDeg o) i j else pure true)
    (n * (n * (n * (4 * Nat.log 2 (entrySize B + 1) + 40)) + n * 2 + 1)) (fun i _ => by
      have := cost_allC_le (List.finRange n) (fun j =>
        if i ≠ j then finCondFastC B (cutDeg o) i j else pure true)
        (n * (n * (4 * Nat.log 2 (entrySize B + 1) + 40)) + n * 2 + 1) (fun j _ => by
          dsimp only
          split_ifs with h
          · exact cost_finCondFastC_le hB _ h
          · simp)
      rwa [List.length_finRange] at this)
  rw [List.length_finRange] at this
  omega

end QuiverMutation.TLP
