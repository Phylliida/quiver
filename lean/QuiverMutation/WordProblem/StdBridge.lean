import QuiverMutation.WordProblem.StdTM

/-!
# Standard machines and their TM0 tables halt together (milestone S-C3)

`docs/size-reduction/BLUEPRINT-S.md`, §4.3 (optional S-C3), and `docs/executable/K211-PORT.md`, §(c),
steps 1–2.

`Exec.stdToTM0 Q nS std` (`Exec/PerProgram.lean`) turns a standard table into a Mathlib TM0 table
with `3 Q` states: the main state `q` writes `w` and goes to the intermediate state
`Q + 2 q' + dirIdx D`, which moves `D` and goes to `q'`. Until now the claim that the two machines halt
together was only argued in docstrings (`stdToTM0`, `Exec/ZFMachine.lean`). Here it is a theorem:

* `stdToTM0_main`, `stdToTM0_mid`: the entries of the TM0 table (index lemmas, first probed in
  `lean/scratch-K211/IndexProbe.lean`);
* `respects_stdToTM0`: one standard step is two TM0 steps, and both machines are stuck together
  (`StateTransition.Respects` with "TM0 configuration = standard configuration");
* **`stdToTM0_halts_iff`**: `(StdTM.ofList Q nS std …).Halts l ↔ (mkTable (3 * Q) nS (stdToTM0 Q nS std) 0 0 0 …).Halts l`,
  for any proofs of the side conditions of `mkTable` (so it applies to the committed tables);
* `tableOK_stdToTM0`, `stdTable`: the side condition `tableOK` follows from `stdOK`.
-/

namespace WordProblem

open Exec

/-! ### The entries of `stdToTM0` -/

theorem getElem?_flatMap_range {α : Type*} (g : ℕ → List α) (c : ℕ) (hg : ∀ Y, (g Y).length = c) :
    ∀ Q Y k, Y < Q → k < c → ((List.range Q).flatMap g)[c * Y + k]? = (g Y)[k]? := by
  intro Q
  induction Q with
  | zero => intro Y k hY; omega
  | succ Q ih =>
    intro Y k hY hk
    have hlen : ((List.range Q).flatMap g).length = c * Q := by
      simp [List.length_flatMap, hg, List.sum_replicate, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge Y Q with h | h
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith), ih Y k h hk]
    · have hYQ : Y = Q := by omega
      subst hYQ
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      congr 1; omega

/-- Main states: entry `i < Q nS` writes and goes to the intermediate state. -/
theorem stdToTM0_main (Q nSym : ℕ) (std : List StdEntry) (i : ℕ) (hi : i < Q * nSym) :
    (stdToTM0 Q nSym std).getD i none =
      (std.getD i none).map fun e => (Q + 2 * e.2.2 + dirIdx e.2.1, .write e.1) := by
  simp only [stdToTM0, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

/-- Intermediate states: state `Q + 2 Y + j` (`j < 2`) moves (`L` for `j = 0`, `R` for `j = 1`) and
goes to `Y`, whatever it reads. -/
theorem stdToTM0_mid (Q nSym : ℕ) (std : List StdEntry) (Y j s : ℕ) (hY : Y < Q) (hj : j < 2)
    (hs : s < nSym) :
    (stdToTM0 Q nSym std).getD (Q * nSym + (2 * nSym * Y + (nSym * j + s))) none =
      some (Y, .move (if j = 0 then .left else .right)) := by
  simp only [stdToTM0, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
    show Q * nSym + (2 * nSym * Y + (nSym * j + s)) - Q * nSym = 2 * nSym * Y + (nSym * j + s)
      by omega,
    getElem?_flatMap_range _ (2 * nSym) (by intro Y; simp; omega) Q Y _ hY (by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega)]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp [List.getElem?_append_left, hs]
  · rw [List.getElem?_append_right (by simp)]
    simp [hs]

theorem dirIdx_lt (D : Turing.Dir) : dirIdx D < 2 := by cases D <;> decide

theorem dir_of_dirIdx (D : Turing.Dir) :
    (if dirIdx D = 0 then Turing.Dir.left else Turing.Dir.right) = D := by
  cases D <;> rfl

/-! ### One standard step is two TM0 steps -/

section Bridge

variable {Q nS : ℕ} {std : List StdEntry} {hQ : 0 < Q} {hS : 0 < nS} {h : stdOK Q nS std = true}

theorem index_lt {q s : ℕ} (hq : q < Q) (hs : s < nS) : nS * q + s < Q * nS := by
  have : nS * q + s < nS * (q + 1) := by rw [Nat.mul_succ]; omega
  have h2 : nS * (q + 1) ≤ nS * Q := Nat.mul_le_mul_left _ hq
  rw [Nat.mul_comm Q nS]
  omega

/-- **Respects**: the TM0 machine of `stdToTM0` simulates the standard machine, with the same
configurations (main states `< Q`). -/
theorem respects_stdToTM0 :
    StateTransition.Respects (StdTM.ofList Q nS std hQ hS h).step
      (Turing.TM0.step (finδ (3 * Q) nS (stdToTM0 Q nS std))) (fun c d => d = c ∧ c.q < Q) := by
  rintro ⟨q, T⟩ _ ⟨rfl, hq⟩
  simp only at hq
  by_cases hs : T.head < nS
  · have hi := index_lt hq hs
    have hfin : finδ (3 * Q) nS (stdToTM0 Q nS std) q T.head =
        (std.getD (nS * q + T.head) none).map fun e =>
          (Q + 2 * e.2.2 + dirIdx e.2.1, Turing.TM0.Stmt.write e.1) := by
      rw [finδ, if_pos ⟨by omega, hs⟩, stdToTM0_main Q nS std _ hi]
    rcases he : std.getD (nS * q + T.head) none with _ | ⟨w, D, q'⟩ <;>
      have he2 := he <;> rw [List.getD_eq_getElem?_getD] at he2
    · -- the standard machine is stuck, so is the TM0 machine
      have hst : (StdTM.ofList Q nS std hQ hS h).step ⟨q, T⟩ = none := by
        simp [StdTM.step, StdTM.ofList, stdδ, hq, hs, he2]
      rw [hst]
      show Turing.TM0.step _ ⟨q, T⟩ = none
      simp [Turing.TM0.step, hfin, he2]
    · obtain ⟨hw, hq'⟩ : w < nS ∧ q' < Q := by
        have := List.all_eq_true.1 h _ (mem_of_getD_eq_some he)
        simpa [stdEntryOK] using this
      have hst : (StdTM.ofList Q nS std hQ hS h).step ⟨q, T⟩ =
          some ⟨q', (T.write w).move D⟩ := by
        simp [StdTM.step, StdTM.ofList, stdδ, hq, hs, he2]
      rw [hst]
      refine ⟨⟨q', (T.write w).move D⟩, ⟨rfl, hq'⟩, ?_⟩
      -- first TM0 step: write `w`, go to the intermediate state
      have h1 : Turing.TM0.step (finδ (3 * Q) nS (stdToTM0 Q nS std)) ⟨q, T⟩ =
          some ⟨Q + 2 * q' + dirIdx D, T.write w⟩ := by
        simp [Turing.TM0.step, hfin, he2]
      -- second TM0 step: move `D`, go to `q'`
      have hmid : finδ (3 * Q) nS (stdToTM0 Q nS std) (Q + 2 * q' + dirIdx D) w =
          some (q', Turing.TM0.Stmt.move D) := by
        have hd := dirIdx_lt D
        rw [finδ, if_pos ⟨by omega, hw⟩,
          show nS * (Q + 2 * q' + dirIdx D) + w = Q * nS + (2 * nS * q' + (nS * dirIdx D + w)) by ring,
          stdToTM0_mid Q nS std q' (dirIdx D) w hq' hd hw, dir_of_dirIdx]
      have h2 : Turing.TM0.step (finδ (3 * Q) nS (stdToTM0 Q nS std))
          ⟨Q + 2 * q' + dirIdx D, T.write w⟩ = some ⟨q', (T.write w).move D⟩ := by
        simp [Turing.TM0.step, Turing.Tape.write, hmid]
      exact Relation.TransGen.head (show _ ∈ _ from h1) (Relation.TransGen.single (show _ ∈ _ from h2))
  · have hst : (StdTM.ofList Q nS std hQ hS h).step ⟨q, T⟩ = none := by
      simp [StdTM.step, StdTM.ofList, stdδ, hs]
    rw [hst]
    show Turing.TM0.step _ ⟨q, T⟩ = none
    simp [Turing.TM0.step, finδ, hs]

/-- The two machines halt together on every tape. -/
theorem stdToTM0_eval_dom (l : List ℕ) :
    (StateTransition.eval (Turing.TM0.step (finδ (3 * Q) nS (stdToTM0 Q nS std)))
      (Turing.TM0.init l)).Dom ↔ (StdTM.ofList Q nS std hQ hS h).Halts l :=
  StateTransition.tr_eval_dom respects_stdToTM0 ⟨rfl, hQ⟩

end Bridge

/-- **The TM0 table of `stdToTM0` halts iff the standard machine halts**, on every tape `l`; the
side conditions of `mkTable` are arbitrary proofs. -/
theorem stdToTM0_halts_iff (Q nS : ℕ) (std : List StdEntry) (hQ : 0 < Q) (hS : 0 < nS)
    (h : stdOK Q nS std = true) (hQ3 : 0 < 3 * Q) (hS' : 0 < nS)
    (hok : tableOK (3 * Q) nS (stdToTM0 Q nS std) = true) (h₀ h0 h1 : 0 < nS) (l : List ℕ) :
    (StdTM.ofList Q nS std hQ hS h).Halts l ↔
      (mkTable (3 * Q) nS (stdToTM0 Q nS std) 0 0 0 hQ3 hS' hok h₀ h0 h1).Halts l :=
  (stdToTM0_eval_dom l).symm

/-! ### The side condition `tableOK` from `stdOK` -/

theorem tableOK_stdToTM0 {Q nS : ℕ} {std : List StdEntry} (h : stdOK Q nS std = true) :
    tableOK (3 * Q) nS (stdToTM0 Q nS std) = true := by
  rw [tableOK, List.all_eq_true]
  intro x hx
  simp only [stdToTM0, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_replicate] at hx
  rcases hx with ⟨i, -, rfl⟩ | ⟨Y, hY, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
  · rcases he : std.getD i none with _ | ⟨w, D, q'⟩
    · rfl
    · have := List.all_eq_true.1 h _ (mem_of_getD_eq_some he)
      simp only [stdEntryOK, Bool.and_eq_true, decide_eq_true_eq] at this
      have hd := dirIdx_lt D
      simp only [Option.map_some, entryOK, Bool.and_eq_true, decide_eq_true_eq]
      omega
  · simp only [entryOK, decide_eq_true_eq]; omega
  · simp only [entryOK, decide_eq_true_eq]; omega

/-- The TM0 table of a standard machine given by a list (`3 Q` states, input symbols `0`). -/
def stdTable (Q nS : ℕ) (std : List StdEntry) (hQ : 0 < Q) (hS : 0 < nS)
    (h : stdOK Q nS std = true) : UnivTable :=
  mkTable (3 * Q) nS (stdToTM0 Q nS std) 0 0 0 (by omega) hS (tableOK_stdToTM0 h) hS hS hS

theorem stdTable_halts_iff (Q nS : ℕ) (std : List StdEntry) (hQ : 0 < Q) (hS : 0 < nS)
    (h : stdOK Q nS std = true) (l : List ℕ) :
    (StdTM.ofList Q nS std hQ hS h).Halts l ↔ (stdTable Q nS std hQ hS h).Halts l :=
  (stdToTM0_eval_dom l).symm

end WordProblem

/-
Axiom check (`lean/scratch-SC/Axioms.lean`, 2026-11-30): `stdToTM0_mid`, `respects_stdToTM0`,
`stdToTM0_halts_iff`, `tableOK_stdToTM0`, `stdTable_halts_iff` depend on
[propext, Classical.choice, Quot.sound]; `stdToTM0_main` on [propext, Quot.sound].
-/
