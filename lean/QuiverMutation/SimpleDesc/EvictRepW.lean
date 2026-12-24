import QuiverMutation.SimpleDesc.EvictRep

/-!
# LEVICT: the worklist PD replay

`LEVICT-PROOF.md` §0.2 step 5 (PD, *any* `i`), implemented with a worklist (§8.1 style, O(1) per pop given the
resident-neighbour lists):

* `nbL c C l`: the neighbours of `l` inside `C` (`m ∈ C`, `m ≠ l`, `G_lm ≠ 0`), increasing (= the lists of
  `EvictSort5.BlkOK.nbr`).
* `repLoop c C fuel W Q`: **fuel = number of pops**. Empty queue: continue at `W`. Otherwise pop the head `l`; if
  `l ∈ C` and `p_l > 0`, fire `l` with a height check and push `nbL c C l` in front of the rest; otherwise drop `l`.
* `pdRepW c C fuel W := repLoop c C (n * fuel) W (toL C)`.
* `pdRepW_ok : ReplayOK pdRepW`; `Rep.work`.

Invariant (given `G_ll = 2` on `C`): every positive label of `C` is in the queue — a firing at `l` changes pairings
only at neighbours of `l` and makes `p_l < 0`. Fuel: pops `≤ |C| + (#firings)(|C| − 1) ≤ n · fuel` when every
positive play has fewer than `fuel` firings.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Phase

variable {n : ℕ}

/-- The neighbours of `l` inside `C`: `m ∈ C`, `m ≠ l`, `G_lm ≠ 0` (increasing). -/
def nbL (c : Ctx n) (C : Finset (Fin n)) (l : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun m => decide (m ∈ C) && decide (m ≠ l) && decide (c.G l m ≠ 0)

/-- **The worklist loop** (fuel = pops): pop the head `l`; fire it (height check) and push its `C`-neighbours in
front if `l ∈ C` and `p_l > 0`, else drop it; an empty queue continues. -/
def repLoop (c : Ctx n) (C : Finset (Fin n)) : ℕ → Vec n → List (Fin n) → PO n
  | _, W, [] => .cont W
  | 0, _, _ :: _ => .oof
  | k + 1, W, l :: Q =>
    if l ∈ C ∧ 0 < c.p W l then (c.chk (c.fire W l)).bind fun W' => repLoop c C k W' (nbL c C l ++ Q)
    else repLoop c C k W Q

/-- **The worklist PD replay**: queue `toL C`, `n · fuel` pops. -/
def pdRepW (c : Ctx n) (C : Finset (Fin n)) (fuel : ℕ) (W : Vec n) : PO n :=
  repLoop c C (n * fuel) W (toL C)

/-! ### Specification -/

lemma rfire_p (c : Ctx n) (W : Vec n) (l m : Fin n) : c.p (c.fire W l) m = c.p W m - c.p W l * c.G l m := by
  simp only [Ctx.p, Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply, add_mul,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

lemma mem_nbL {c : Ctx n} {C : Finset (Fin n)} {l m : Fin n} : m ∈ nbL c C l ↔ m ∈ C ∧ m ≠ l ∧ c.G l m ≠ 0 := by
  simp [nbL, and_assoc]

lemma nbL_length (c : Ctx n) (C : Finset (Fin n)) {l : Fin n} (hl : l ∈ C) : (nbL c C l).length + 1 ≤ C.card := by
  have hnd : (nbL c C l).Nodup := (List.nodup_finRange n).filter _
  have hsub : (nbL c C l).toFinset ⊆ C.erase l := fun m hm => by
    rw [List.mem_toFinset, mem_nbL] at hm
    exact Finset.mem_erase.2 ⟨hm.2.1, hm.1⟩
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem hl] at h1
  have : 0 < C.card := Finset.card_pos.2 ⟨l, hl⟩
  omega

/-- Every outcome of the worklist loop is a checked positive play, given the queue invariant. -/
lemma repLoop_rp (c : Ctx n) (C : Finset (Fin n)) : ∀ (k : ℕ) (W : Vec n) (Q : List (Fin n)),
    ((∀ l ∈ C, c.G l l = 2) → ∀ m ∈ C, 0 < c.p W m → m ∈ Q) → RP c C W (repLoop c C k W Q)
  | k, W, [], hI => by
    have e : repLoop c C k W [] = .cont W := by cases k <;> rfl
    rw [e]
    refine RP.done fun hd m hm => ?_
    by_contra h
    push Not at h
    exact List.not_mem_nil (hI hd m hm h)
  | 0, W, l :: Q, _ => RP.oof
  | k + 1, W, l :: Q, hI => by
    simp only [repLoop]
    split_ifs with hf
    · by_cases hc : ∃ W', c.chk (c.fire W l) = .cont W'
      · obtain ⟨W', hW'⟩ := hc
        have e := chk_cont_self hW'; subst e
        rw [hW']
        simp only [PO.bind]
        refine RP.step hf.1 hf.2 hW' (repLoop_rp c C k _ _ fun hd m hm hp => ?_)
        rw [rfire_p] at hp
        by_cases hml : m = l
        · subst hml
          rw [hd m hm] at hp
          linarith [hf.2]
        · by_cases hG : c.G l m = 0
          · rw [hG, mul_zero, sub_zero] at hp
            have := hI hd m hm hp
            rcases List.mem_cons.1 this with h | h
            · exact absurd h hml
            · exact List.mem_append_right _ h
          · exact List.mem_append_left _ (mem_nbL.2 ⟨hm, hml, hG⟩)
      · push Not at hc
        rw [bind_of_not_cont _ hc]
        exact RP.halt hf.1 hf.2 hc
    · refine repLoop_rp c C k W Q fun hd m hm hp => ?_
      rcases List.mem_cons.1 (hI hd m hm hp) with h | h
      · subst h; exact absurd ⟨hm, hp⟩ hf
      · exact h

/-- The worklist loop does not run out of fuel when the pops are paid: every queue entry costs one, and every
firing (at most `B` more) pushes at most `|C| − 1` entries. -/
lemma repLoop_fuel (c : Ctx n) (C : Finset (Fin n)) : ∀ (k B : ℕ) (W : Vec n) (Q : List (Fin n)),
    PlayLt c C W (B + 1) → Q.length + B * (C.card - 1) ≤ k → repLoop c C k W Q ≠ .oof
  | k, B, W, [], _, _ => by cases k <;> simp [repLoop]
  | 0, B, W, l :: Q, _, hk => by simp at hk
  | k + 1, B, W, l :: Q, hP, hk => by
    simp only [repLoop]
    split_ifs with hf
    · by_cases hc : ∃ W', c.chk (c.fire W l) = .cont W'
      · obtain ⟨W', hW'⟩ := hc
        have e := chk_cont_self hW'; subst e
        rw [hW']
        simp only [PO.bind]
        have hP' := hP.fire hf.1 hf.2
        obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by have := hP'.pos; omega⟩
        refine repLoop_fuel c C k B' _ _ hP' ?_
        have hnb := nbL_length c C hf.1
        have e2 : (B' + 1) * (C.card - 1) = B' * (C.card - 1) + (C.card - 1) := by ring
        simp only [List.length_append, List.length_cons] at hk ⊢
        omega
      · push Not at hc
        rw [bind_of_not_cont _ hc]
        exact chk_ne_oof c _
    · refine repLoop_fuel c C k B W Q hP ?_
      simp only [List.length_cons] at hk
      omega

/-- **The worklist replay satisfies the replay specification.** -/
theorem pdRepW_ok : ReplayOK (fun _ c => pdRepW c) := by
  refine ⟨fun c C k W => repLoop_rp c C _ W _ fun _ m hm _ => mem_toL.2 hm, fun {n} c C k W h => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := h.pos; omega⟩
  refine repLoop_fuel c C _ k' W _ h ?_
  rw [toL_length]
  have hm : C.card ≤ n := by simpa using Finset.card_le_univ C
  have h1 : k' * (C.card - 1) ≤ k' * n := Nat.mul_le_mul_left k' (by omega)
  have h2 : n * (k' + 1) = k' * n + n := by ring
  omega

/-- **The worklist replay** as a `Rep`. -/
def Rep.work : Rep := ⟨fun _ c => pdRepW c, pdRepW_ok⟩

end QuiverMutation.SimpleDesc.Evict
