import QuiverMutation.BooneDeg.KLevel
import QuiverMutation.BooneDeg.Oracle

/-!
# BOONEDEG, part A10: the word problem is truth-table reducible to the goal component

`qsW cr w`: all labels recorded by `markPass` on all blocks `a ≤ b ≤ m` of the parsed word (no oracle);
`HW cr w ans`: `decideK` with the oracle read off the answer list. **`wp_iff_HW`** and, given the
primitive recursiveness of `qsW` and `HW`, **`wp_le_comp_of_primrec`**.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

variable {d : ℕ} (cr : List (CRule d))

local notation "rsC" => cr.map CRule.toRule
local notation "nC" => List.length (List.map CRule.toRule cr)

/-- The labels queried for a block. -/
def labelsOf (syls : List (TSyl d)) : List (Vec d) :=
  (markPass cr (reduceT cr syls).1 (reduceT cr syls).2.reverse).2

/-- All queries of a word. -/
def qsW (w : Word (Gens d nC)) : List (Vec d) :=
  (List.range ((signsOf (w.map (parseL cr))).length + 1)).flatMap fun a =>
    (List.range ((signsOf (w.map (parseL cr))).length + 1)).flatMap fun b =>
      labelsOf cr (blockSyl (w.map (parseL cr)) a b)

/-- The oracle read off an answer list. -/
def lookupO (Q : List (Vec d)) (ans : List Bool) (p : Vec d) : Bool := ans.getD (Q.idxOf p) false

/-- The truth table. -/
def HW (w : Word (Gens d nC)) (ans : List Bool) : Bool := decideK cr (lookupO (qsW cr w) ans) w

theorem lookupO_map {Q : List (Vec d)} {p : Vec d} (hp : p ∈ Q) (O : Vec d → Bool) :
    lookupO Q (Q.map O) p = O p := by
  have hlt : Q.idxOf p < Q.length := List.idxOf_lt_length_of_mem hp
  rw [lookupO, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]

theorem blockMem_congr {O₁ O₂ : Vec d → Bool} {syls : List (TSyl d)}
    (h : ∀ p ∈ labelsOf cr syls, O₁ p = O₂ p) : blockMem cr O₁ syls = blockMem cr O₂ syls := by
  unfold blockMem
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h' p hp => (h p hp) ▸ h' p hp, fun h' p hp => (h p hp).symm ▸ h' p hp⟩

theorem decideK_eq_HW (O : Vec d → Bool) (w : Word (Gens d nC)) :
    decideK cr O w = HW cr w ((qsW cr w).map O) := by
  unfold HW decideK
  congr 2
  rw [kRun_congr]
  intro a b hab hb
  refine blockMem_congr cr fun p hp => (lookupO_map ?_ O).symm
  simp only [qsW, List.mem_flatMap, List.mem_range]
  exact ⟨a, by omega, b, by omega, hp⟩

variable (goal : Vec d)

theorem wp_iff_HW (w : Word (Gens d nC)) :
    IsTrivial (rels rsC goal) w ↔
      HW cr w ((qsW cr w).map fun p => @decide (p ∈ compS rsC goal) (Classical.dec _)) = true := by
  rw [wp_iff_decideK, decideK_eq_HW]

/-- **The word problem is Turing reducible to the goal component**, given the primitive recursiveness of
the (oracle-free) query list and truth table. -/
theorem wp_le_comp_of_primrec (hq : Primrec (qsW cr)) (hH : Primrec₂ (HW cr)) :
    TuringReducible (CEFam.chiP (IsTrivial (rels rsC goal))) (CEFam.chiP (compS rsC goal)) := by
  classical
  refine turing_of_tt hq hH fun w => ?_
  rw [wp_iff_HW]
  congr! 3

end BooneDeg
