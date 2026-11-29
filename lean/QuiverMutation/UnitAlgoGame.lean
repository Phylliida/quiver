import QuiverMutation.UnitAlgoDefs

/-!
# The source game never fails under its invariants

Fix a game `(H, d)` started at `M₀` (global mutation list `ms₀`). States are runs `ks` from `M₀`: the matrix is
`mutateSeq ks M₀` and the list `ms₀ ++ ks`. `GameHyp` asks for a predicate `Good` on runs that implies the guard
and acyclicity of `H`, and survives every legal move (`StepOK`); plus positive definiteness of the Cartan matrix of
`H` at the start (for `posCount_le`).

* `ancLoop_spec`: from a pickable `i` the ancestor loop succeeds with legal zero moves, empties the strict ancestors
  of `i` and keeps the row of `d`;
* `fireC_spec`: one round adds exactly one positive move;
* `gameC_spec`: with `posCount + fuel = n³ + 1` the game ends **done** (`z ≤ 0` on `H`) or **blocked** (some
  `z_i > 0`, none pickable), never **failed**: running out of fuel would mean `n³ + 1` positive moves.
-/

namespace QuiverMutation

open Matrix Costed

variable {n : ℕ}

namespace UnitAlgo

/-! ### Values of the pieces -/

lemma mutG_val (k : Fin n) (M : Mat n) (ms : List (Fin n)) :
    (mutG k M ms).val = if guardOK (mutate k M) then some (mutate k M, ms ++ [k]) else none := rfl

lemma ancLoop_val_zero (H : Finset (Fin n)) (i : Fin n) (M : Mat n) (ms : List (Fin n)) :
    (ancLoop H i 0 M ms).val = if ancSet M H i = ∅ then some (M, ms) else none := rfl

lemma ancLoop_val_empty (H : Finset (Fin n)) (i : Fin n) (f : ℕ) (M : Mat n) (ms : List (Fin n))
    (he : ancSet M H i = ∅) : (ancLoop H i (f + 1) M ms).val = some (M, ms) := by
  simp only [ancLoop, val_bind, if_pos he, val_pure]

lemma ancLoop_val_step (H : Finset (Fin n)) (i : Fin n) (f : ℕ) (M : Mat n) (ms : List (Fin n))
    (he : ¬ ancSet M H i = ∅) {a : Fin n}
    (hf : (List.finRange n).find? (fun a => decide (a ∈ ancSet M H i) && isSrcB M H a) = some a)
    {M' : Mat n} {ms' : List (Fin n)} (hm : (mutG a M ms).val = some (M', ms')) :
    (ancLoop H i (f + 1) M ms).val = (ancLoop H i f M' ms').val := by
  simp only [ancLoop, val_bind, if_neg he, hf, hm]

lemma fireC_val_some (H : Finset (Fin n)) (i : Fin n) (M : Mat n) (ms : List (Fin n)) {M1 : Mat n}
    {ms1 : List (Fin n)} (h : (ancLoop H i n M ms).val = some (M1, ms1)) :
    (fireC H i M ms).val = (mutG i M1 ms1).val := by
  simp only [fireC, val_bind, h]

lemma gameC_val_zero (H : Finset (Fin n)) (d : Fin n) (M : Mat n) (ms : List (Fin n)) :
    (gameC H d 0 M ms).val = .failed := rfl

lemma gameC_val_done (H : Finset (Fin n)) (d : Fin n) (f : ℕ) (M : Mat n) (ms : List (Fin n))
    (h : ∀ i ∈ H, M d i ≤ 0) : (gameC H d (f + 1) M ms).val = .done M ms := by
  simp only [gameC, val_bind, if_pos h, val_pure]

lemma gameC_val_blocked (H : Finset (Fin n)) (d : Fin n) (f : ℕ) (M : Mat n) (ms : List (Fin n))
    (h : ¬ ∀ i ∈ H, M d i ≤ 0) (hf : (List.finRange n).find? (pickB M H d) = none) :
    (gameC H d (f + 1) M ms).val = .blocked M ms := by
  simp only [gameC, val_bind, if_neg h, hf, val_pure]

lemma gameC_val_fire (H : Finset (Fin n)) (d : Fin n) (f : ℕ) (M : Mat n) (ms : List (Fin n))
    (h : ¬ ∀ i ∈ H, M d i ≤ 0) {i : Fin n} (hf : (List.finRange n).find? (pickB M H d) = some i)
    {M' : Mat n} {ms' : List (Fin n)} (hm : (fireC H i M ms).val = some (M', ms')) :
    (gameC H d (f + 1) M ms).val = (gameC H d f M' ms').val := by
  simp only [gameC, val_bind, if_neg h, hf, hm]

lemma mutateSeq_snoc (ks : List (Fin n)) (k : Fin n) (M : Mat n) :
    mutateSeq (ks ++ [k]) M = mutate k (mutateSeq ks M) := by
  rw [mutateSeq_append]; rfl

/-! ### The game hypotheses -/

/-- What a game needs: the start, and a predicate `Good` on runs implying the guard and acyclicity of `H` and
surviving legal moves. -/
structure GameHyp (H : Finset (Fin n)) (d : Fin n) (M0 : Mat n) (Good : List (Fin n) → Prop) : Prop where
  hd : d ∉ H
  skew : IsSkew M0
  pd : UGFinite.PosDefZ (cartanOff (restrictM M0 (insert d H)) d)
  guard : ∀ ks, Good ks → guardOK (mutateSeq ks M0) = true
  rank : ∀ ks, Good ks → ∃ r, RankIn (mutateSeq ks M0) H r
  step : ∀ ks k, Good ks → StepOK H d (mutateSeq ks M0) k → Good (ks ++ [k])

/-- The specification of a game result. -/
def GameRes (H : Finset (Fin n)) (d : Fin n) (M0 : Mat n) (ms0 : List (Fin n)) (Good : List (Fin n) → Prop) :
    GOut n → Prop
  | .done M ms => ∃ ks, M = mutateSeq ks M0 ∧ ms = ms0 ++ ks ∧ Good ks ∧ ∀ j ∈ H, M d j ≤ 0
  | .blocked M ms => ∃ ks, M = mutateSeq ks M0 ∧ ms = ms0 ++ ks ∧ Good ks ∧ (∃ i ∈ H, 0 < M d i) ∧
      ∀ i ∈ H, 0 < M d i → ∃ a ∈ ancSet M H i, M d a ≠ 0
  | .failed => False

section Game

variable {H : Finset (Fin n)} {d : Fin n} {M0 : Mat n} {ms0 : List (Fin n)} {Good : List (Fin n) → Prop}

/-- A legal move keeps `Good`, passes the guard, and `mutG` performs it. -/
lemma mutG_step (G : GameHyp H d M0 Good) {ks : List (Fin n)} {k : Fin n} (hG : Good ks)
    (hk : StepOK H d (mutateSeq ks M0) k) :
    (mutG k (mutateSeq ks M0) (ms0 ++ ks)).val = some (mutateSeq (ks ++ [k]) M0, ms0 ++ (ks ++ [k])) ∧
      Good (ks ++ [k]) := by
  have hG' := G.step ks k hG hk
  have hg := G.guard _ hG'
  rw [mutateSeq_snoc] at hg
  refine ⟨?_, hG'⟩
  rw [mutG_val, if_pos hg, mutateSeq_snoc, List.append_assoc]

/-- **The ancestor loop.** -/
lemma ancLoop_spec (G : GameHyp H d M0 Good) {i : Fin n} (hi : i ∈ H) :
    ∀ f ks, Good ks → ValidRun H d M0 ks →
      (∀ a ∈ ancSet (mutateSeq ks M0) H i, mutateSeq ks M0 d a = 0) →
      (ancSet (mutateSeq ks M0) H i).card ≤ f →
      ∃ ks', (ancLoop H i f (mutateSeq ks M0) (ms0 ++ ks)).val =
          some (mutateSeq (ks ++ ks') M0, ms0 ++ (ks ++ ks')) ∧
        Good (ks ++ ks') ∧ ValidRun H d M0 (ks ++ ks') ∧ posCount d M0 (ks ++ ks') = posCount d M0 ks ∧
        ancSet (mutateSeq (ks ++ ks') M0) H i = ∅ ∧ ∀ j, mutateSeq (ks ++ ks') M0 d j = mutateSeq ks M0 d j := by
  intro f
  induction f with
  | zero =>
    intro ks hG hv hz hc
    have he : ancSet (mutateSeq ks M0) H i = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    refine ⟨[], ?_, ?_⟩
    · rw [ancLoop_val_zero, if_pos he, List.append_nil]
    · rw [List.append_nil]; exact ⟨hG, hv, rfl, he, fun _ => rfl⟩
  | succ f ih =>
    intro ks hG hv hz hc
    set M := mutateSeq ks M0 with hMdef
    by_cases he : ancSet M H i = ∅
    · refine ⟨[], ?_, ?_⟩
      · rw [ancLoop_val_empty _ _ _ _ _ he, List.append_nil]
      · rw [List.append_nil]; exact ⟨hG, hv, rfl, he, fun _ => rfl⟩
    have hsk : IsSkew M := mutateSeq_isSkew ks G.skew
    obtain ⟨r, hr⟩ := G.rank ks hG
    -- a source among the strict ancestors exists, so the search succeeds
    have hfind : ∃ a, (List.finRange n).find? (fun a => decide (a ∈ ancSet M H i) && isSrcB M H a) = some a := by
      cases hf : (List.finRange n).find? (fun a => decide (a ∈ ancSet M H i) && isSrcB M H a) with
      | some a => exact ⟨a, rfl⟩
      | none =>
        exfalso
        obtain ⟨a, ha, hsrc⟩ := exists_src_in_anc hsk hr (Finset.nonempty_iff_ne_empty.2 he)
        have := List.find?_eq_none.1 hf a (List.mem_finRange a)
        simp only [ha, decide_true, isSrcB, Bool.true_and, decide_eq_true_eq] at this
        exact this hsrc
    obtain ⟨a, hfa⟩ := hfind
    have hpa := List.find?_some hfa
    simp only [Bool.and_eq_true, decide_eq_true_eq, isSrcB] at hpa
    obtain ⟨haA, hsrc⟩ := hpa
    have haH : a ∈ H := ancSet_subset haA
    have hza : M d a = 0 := hz a haA
    have hda : d ≠ a := fun h => G.hd (h ▸ haH)
    have hai : a ≠ i := fun h => not_mem_ancSet_self hr hi (h ▸ haA)
    have hstep : StepOK H d M a := ⟨haH, hsrc, hza.ge⟩
    obtain ⟨hmut, hG'⟩ := mutG_step (ms0 := ms0) G hG hstep
    have hv' := validRun_snoc hv hstep
    have hrow : ∀ j, mutateSeq (ks ++ [a]) M0 d j = M d j := by
      rw [mutateSeq_snoc]; exact mutate_row_zero hda hza
    have hsub : ancSet (mutateSeq (ks ++ [a]) M0) H i ⊆ (ancSet M H i).erase a := by
      rw [mutateSeq_snoc]; exact ancSet_mutate_subset hsk haH hsrc hai hi
    have hz' : ∀ b ∈ ancSet (mutateSeq (ks ++ [a]) M0) H i, mutateSeq (ks ++ [a]) M0 d b = 0 := fun b hb => by
      rw [hrow]; exact hz b (Finset.mem_of_mem_erase (hsub hb))
    have hc' : (ancSet (mutateSeq (ks ++ [a]) M0) H i).card ≤ f := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem haA
      omega
    obtain ⟨ks', hval, hG'', hv'', hpc, he', hrow'⟩ := ih (ks ++ [a]) hG' hv' hz' hc'
    refine ⟨a :: ks', ?_, ?_⟩
    · rw [ancLoop_val_step _ _ _ _ _ he hfa hmut, hval, List.append_assoc]; rfl
    · rw [show ks ++ a :: ks' = ks ++ [a] ++ ks' by simp]
      refine ⟨hG'', hv'', ?_, he', fun j => (hrow' j).trans (hrow j)⟩
      have h0 : mutateSeq ks M0 d a = 0 := hza
      rw [hpc, posCount_snoc, if_neg (by omega), Nat.add_zero]

/-- **One round fires one positive vertex.** -/
lemma fireC_spec (G : GameHyp H d M0 Good) {ks : List (Fin n)} (hG : Good ks) (hv : ValidRun H d M0 ks)
    {i : Fin n} (hp : pickB (mutateSeq ks M0) H d i = true) :
    ∃ ks', (fireC H i (mutateSeq ks M0) (ms0 ++ ks)).val = some (mutateSeq (ks ++ ks') M0, ms0 ++ (ks ++ ks')) ∧
      Good (ks ++ ks') ∧ ValidRun H d M0 (ks ++ ks') ∧ posCount d M0 (ks ++ ks') = posCount d M0 ks + 1 := by
  simp only [pickB, decide_eq_true_eq] at hp
  obtain ⟨hi, hzi, hz⟩ := hp
  have hc : (ancSet (mutateSeq ks M0) H i).card ≤ n := by
    have := Finset.card_le_univ (ancSet (mutateSeq ks M0) H i); simpa using this
  obtain ⟨ks1, hval, hG1, hv1, hpc1, he1, hrow1⟩ := ancLoop_spec (ms0 := ms0) G hi n ks hG hv hz hc
  set M1 := mutateSeq (ks ++ ks1) M0 with hM1
  have hsk1 : IsSkew M1 := mutateSeq_isSkew _ G.skew
  have hsrc : ∀ j ∈ H, 0 ≤ M1 i j := fun j hj => by
    by_contra hneg
    have hji : 0 < M1 j i := by rw [hsk1 i j]; omega
    have := mem_ancSet_base hj hji
    rw [he1] at this; exact absurd this (Finset.notMem_empty _)
  have hzi1 : 0 < M1 d i := by rw [hrow1]; exact hzi
  have hstep : StepOK H d M1 i := ⟨hi, hsrc, hzi1.le⟩
  obtain ⟨hmut, hG2⟩ := mutG_step (ms0 := ms0) G hG1 hstep
  refine ⟨ks1 ++ [i], ?_, ?_⟩
  · rw [fireC_val_some _ _ _ _ hval, hmut, List.append_assoc]
  · rw [← List.append_assoc]
    refine ⟨hG2, validRun_snoc hv1 hstep, ?_⟩
    rw [posCount_snoc, hpc1, if_pos hzi1]

/-- **The game ends done or blocked.** -/
theorem gameC_spec (G : GameHyp H d M0 Good) :
    ∀ f ks, Good ks → ValidRun H d M0 ks → posCount d M0 ks + f = fuel n →
      GameRes H d M0 ms0 Good (gameC H d f (mutateSeq ks M0) (ms0 ++ ks)).val := by
  intro f
  induction f with
  | zero =>
    intro ks _ hv hpc
    have := posCount_le G.hd G.skew G.pd hv
    unfold fuel at hpc; omega
  | succ f ih =>
    intro ks hG hv hpc
    set M := mutateSeq ks M0 with hMdef
    by_cases hdone : ∀ i ∈ H, M d i ≤ 0
    · rw [gameC_val_done _ _ _ _ _ hdone]; exact ⟨ks, rfl, rfl, hG, hdone⟩
    · cases hf : (List.finRange n).find? (pickB M H d) with
      | none =>
        rw [gameC_val_blocked _ _ _ _ _ hdone hf]
        refine ⟨ks, rfl, rfl, hG, ?_, fun i hi hzi => ?_⟩
        · push Not at hdone; exact hdone
        · have := List.find?_eq_none.1 hf i (List.mem_finRange i)
          simp only [pickB, decide_eq_true_eq, not_and, not_forall] at this
          obtain ⟨a, ha, hne⟩ := this hi hzi
          exact ⟨a, ha, hne⟩
      | some i =>
        obtain ⟨ks', hval, hG', hv', hpc'⟩ := fireC_spec (ms0 := ms0) G hG hv (List.find?_some hf)
        rw [gameC_val_fire _ _ _ _ _ hdone hf hval]
        exact ih (ks ++ ks') hG' hv' (by omega)

/-- The game from its start. -/
theorem gameC_spec_start (G : GameHyp H d M0 Good) (hG : Good []) :
    GameRes H d M0 ms0 Good (gameC H d (fuel n) M0 ms0).val := by
  have := gameC_spec (ms0 := ms0) G (fuel n) [] hG validRun_nil (by simp)
  simpa using this

end Game

end UnitAlgo

end QuiverMutation
