import QuiverMutation.SimpleDesc.PhaseGen

/-!
# PHASE: the growth vector (`PHASE-PROOF.md` §2, the parts not using the classification)

* `Dom G A D`: `D` is a *dominant vector* of the occupied set `A` (`D ≥ 1` on `A`, `0` off `A`, `(G D)_l ≥ 0` on
  `A`). `Below G A b`: `b` lies below every dominant vector of `A`.
* `Below.insert` (Lemma 2.2, insertion), `growLoop_below` (Lemma 2.2, increments): the growth vector stays below
  every dominant vector.
* `indef_no_dom` (clear-at-7): if the growth vector reports `indef`, then `A` has no dominant vector with entries
  `≤ 6`. (With Lemmas 2.3–2.4 — every positive semidefinite occupied set has one — this is Corollary 2.5.)
* `growLoop_ne_oof`: `6|A| + 1` units of fuel always suffice.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-- A dominant vector of `A`. -/
def Dom (G : Mat n) (A : Finset (Fin n)) (D : Vec n) : Prop :=
  (∀ l ∈ A, 1 ≤ D l) ∧ (∀ l, l ∉ A → D l = 0) ∧ ∀ l ∈ A, 0 ≤ gb G D l

/-- `b` lies below every dominant vector of `A`. -/
def Below (G : Mat n) (A : Finset (Fin n)) (b : Vec n) : Prop := ∀ D, Dom G A D → ∀ l, b l ≤ D l

/-- Off-diagonal entries are nonpositive on `A`. -/
def Obt (G : Mat n) (A : Finset (Fin n)) : Prop := ∀ l ∈ A, ∀ m ∈ A, l ≠ m → G l m ≤ 0

lemma below_empty (G : Mat n) : Below G ∅ 0 := fun D hD l => by
  rw [hD.2.1 l (by simp)]; simp

/-- **Lemma 2.2 (insertion).** -/
lemma Below.insert {G : Mat n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hB : Below G A b)
    (hj : j ∉ A) (hob : Obt G (insert j A)) : Below G (insert j A) (Function.update b j 1) := by
  intro D hD l
  obtain ⟨h1, h0, hg⟩ := hD
  -- the restriction of `D` to `A` is dominant for `A`
  set D' := Function.update D j 0 with hD'
  have hdom : Dom G A D' := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · have hmj : m ≠ j := fun e => hj (e ▸ hm)
      rw [hD', Function.update_of_ne hmj]; exact h1 m (mem_insert_of_mem hm)
    · by_cases hmj : m = j
      · rw [hD', hmj, Function.update_self]
      · rw [hD', Function.update_of_ne hmj]; exact h0 m (by simp [hmj, hm])
    · have hmj : m ≠ j := fun e => hj (e ▸ hm)
      have hsplit : gb G D' m = gb G D m - G m j * D j := by
        unfold gb
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun x => G m x * D x)
          (Finset.mem_univ j)]
        rw [hD', Function.update_self]
        have : ∑ x ∈ Finset.univ.erase j, G m x * Function.update D j 0 x =
            ∑ x ∈ Finset.univ.erase j, G m x * D x :=
          Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [this]; ring
      have := hg m (mem_insert_of_mem hm)
      have := hob m (mem_insert_of_mem hm) j (mem_insert_self _ _) hmj
      have := h1 j (mem_insert_self _ _)
      rw [hsplit]; nlinarith
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]; exact h1 j (mem_insert_self _ _)
  · rw [Function.update_of_ne hlj]
    have := hB D' hdom l
    rwa [hD', Function.update_of_ne hlj] at this

/-- The increment of the growth vector stays below every dominant vector (Lemma 2.2). -/
lemma below_step {G : Mat n} {A : Finset (Fin n)} {b : Vec n} (hB : Below G A b) (hob : Obt G A)
    (hb0 : ∀ m, m ∉ A → b m = 0) {l : Fin n} (hl : l ∈ A) (hneg : gb G b l < 0) (hdiag : G l l = 2) :
    Below G A (b + ev l) := by
  intro D hD m
  have hbD := hB D hD
  have hlt : b l < D l := by
    by_contra hge
    push Not at hge
    have heq : b l = D l := le_antisymm (hbD l) hge
    have : gb G D l ≤ gb G b l := by
      unfold gb
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hxl : x = l
      · rw [hxl, heq]
      · by_cases hxA : x ∈ A
        · exact mul_le_mul_of_nonpos_left (hbD x) (hob l hl x hxA (Ne.symm hxl))
        · rw [hb0 x hxA, hD.2.1 x hxA]
    have := hD.2.2 l hl
    omega
  simp only [Pi.add_apply, ev, Pi.single_apply]
  split_ifs with hml
  · subst hml; omega
  · simpa using hbD m

/-- The growth loop keeps the growth vector below every dominant vector, and reports `indef` only if there is
no dominant vector with entries `≤ 6` (**clear-at-7**). -/
lemma growLoop_below {G : Mat n} {A : Finset (Fin n)} (hob : Obt G A) (hdiag : ∀ l, G l l = 2) :
    ∀ (k : ℕ) (b : Vec n), Below G A b → (∀ m, m ∉ A → b m = 0) →
      (∀ b', growLoop G A k b = .ok b' → Below G A b') ∧
      (growLoop G A k b = .indef → ¬ ∃ D, Dom G A D ∧ ∀ l, D l ≤ 6)
  | 0, b, _, _ => by simp [growLoop]
  | k + 1, b, hB, hb0 => by
    unfold growLoop
    split
    · exact ⟨fun b' h => by simp only [GO.ok.injEq] at h; exact h ▸ hB, fun h => by simp at h⟩
    · rename_i l hfl
      have hl' := List.find?_some hfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      obtain ⟨hlA, hneg⟩ := hl'
      split_ifs with h6
      · refine ⟨fun b' h => by simp at h, fun _ => ?_⟩
        rintro ⟨D, hD, hD6⟩
        -- `b_l = 6 ≤ D_l ≤ 6`, so `(G b)_l ≥ (G D)_l ≥ 0`
        have hbD := hB D hD
        have heq : b l = D l := le_antisymm (hbD l) (by rw [h6]; exact hD6 l)
        have : gb G D l ≤ gb G b l := by
          unfold gb
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hxl : x = l
          · rw [hxl, heq]
          · by_cases hxA : x ∈ A
            · exact mul_le_mul_of_nonpos_left (hbD x) (hob l hlA x hxA (Ne.symm hxl))
            · rw [hb0 x hxA, hD.2.1 x hxA]
        have := hD.2.2 l hlA
        omega
      · exact growLoop_below hob hdiag k _ (below_step hB hob hb0 hlA hneg (hdiag l))
          (fun m hm => by
            have hml : m ≠ l := fun e => hm (e ▸ hlA)
            simp [ev, Pi.single_apply, hml, hb0 m hm])

/-- **Fuel of the growth loop**: `Σ_{l∈A} (6 − b_l) + 1` increments always suffice. -/
lemma growLoop_ne_oof {G : Mat n} {A : Finset (Fin n)} :
    ∀ (k : ℕ) (b : Vec n), (∀ l, b l ≤ 6) → (∑ l ∈ A, (6 - b l)) < k → growLoop G A k b ≠ .oof
  | 0, b, _, hk => by
    exfalso
    have : 0 ≤ ∑ l ∈ A, (6 - b l) := Finset.sum_nonneg fun l _ => by have := ‹∀ l, b l ≤ 6› l; omega
    omega
  | k + 1, b, h6, hk => by
    unfold growLoop
    split
    · simp
    · rename_i l hfl
      have hl' := List.find?_some hfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      split_ifs with hb6
      · simp
      · have hlt : b l < 6 := lt_of_le_of_ne (h6 l) hb6
        refine growLoop_ne_oof k _ (fun m => ?_) ?_
        · have := h6 m
          simp only [Pi.add_apply, ev, Pi.single_apply]
          split_ifs with hml
          · subst hml; omega
          · omega
        · have hsum : ∑ m ∈ A, (6 - (b + ev l) m) = ∑ m ∈ A, (6 - b m) - 1 := by
            rw [← Finset.add_sum_erase _ _ hl'.1, ← Finset.add_sum_erase _ (fun m => 6 - b m) hl'.1]
            have : ∑ m ∈ A.erase l, (6 - (b + ev l) m) = ∑ m ∈ A.erase l, (6 - b m) :=
              Finset.sum_congr rfl fun m hm => by
                simp [ev, Pi.single_apply, Finset.ne_of_mem_erase hm]
            rw [this]; simp [ev]; ring
          omega

end QuiverMutation.SimpleDesc.Phase
