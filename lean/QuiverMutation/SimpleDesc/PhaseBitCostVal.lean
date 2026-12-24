import QuiverMutation.SimpleDesc.PhaseBitCostDefs
import QuiverMutation.SimpleDesc.PhaseCostKVal

/-!
# PHASE with bit costs: same values and operation counts as PCOST's costed versions

`BC.toC` forgets the operand bound; each instrumented program maps to PCOST's costed program:
`(descendPhKB F U h₀ fuel).toC = descendPhKC F U h₀ fuel` and
`(descendPhKLB F U h₀ fuel N).toC = descendPhKLC F U h₀ fuel N` (every input). Hence the values are
`descendPhK`/`descendPhKL` (`descendPhKC_val`, `descendPhKLC_val`) and the operation counts are bounded by
`descendPhKC_cost_le`/`descendPhKLC_cost_le`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

lemma toC_gsolveB : ∀ (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ), (gsolveB k M r).toC = gsolveC k M r
  | 0, _, _ => rfl
  | k + 1, M, r => by
    simp only [gsolveB, gsolveC, BC.toC_bind, toC_btick]
    congr 1; funext u
    cases (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with
    | none => rfl
    | some i =>
      simp only [BC.toC_bind, toC_btick, toC_gsolveB k, BC.toC_pure]

lemma toC_growLoopB (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (b g : Vec n), (growLoopB G A k b g).toC = growLoopC G A k b g
  | 0, _, _ => rfl
  | k + 1, b, g => by
    simp only [growLoopB, growLoopC, BC.toC_bind, toC_btick]
    congr 1; funext u
    cases (List.finRange n).find? (fun l => decide (l ∈ A) && decide (g l < 0)) with
    | none => rfl
    | some l =>
      simp only [BC.toC_bind, toC_btick]
      congr 1; funext v
      split_ifs
      · rfl
      · simp only [BC.toC_bind, toC_btick, toC_growLoopB G A k]

lemma toC_frontLoopB (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (PR : Finset (Fin n) × Finset (Fin n)), (frontLoopB G A k PR).toC = frontLoopC G A k PR
  | 0, _ => rfl
  | k + 1, PR => by
    simp only [frontLoopB, frontLoopC, BC.toC_bind, toC_btick, toC_frontLoopB G A k]

lemma toC_compKB (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : (compKB G A j).toC = compKC G A j := by
  simp only [compKB, compKC, BC.toC_bind, toC_frontLoopB, BC.toC_pure]

namespace Ctx

variable (c : Ctx n)

lemma toC_bindKB (r : PO n × KS) (f : Vec n → KS → BC (PO n × KS)) :
    (bindKB r f).toC = bindKC r (fun W s => (f W s).toC) := by
  rcases r with ⟨_ | _ | _ | _ | _, s⟩ <;> rfl

lemma toC_fireKB (W : Vec n) (i : Fin n) (a : ℤ) (s : KS) (k : Vec n → KS → BC (PO n × KS)) :
    (c.fireKB W i a s k).toC = c.fireKC W i a s (fun W s => (k W s).toC) := by
  simp only [fireKB, fireKC, BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs
  · rfl
  · simp only [BC.toC_bind, toC_btick]
    congr 1; funext v
    cases hcheck c.H (c.ht (W + a • ev i)) <;> rfl

lemma toC_sweepKB : ∀ (l : List (Fin n)) (W : Vec n) (s : KS), (c.sweepKB l W s).toC = c.sweepKC l W s
  | [], _, _ => rfl
  | i :: l, W, s => by
    simp only [sweepKB, sweepKC, BC.toC_bind, toC_btick, toC_fireKB]
    congr 1; funext u; congr 1; funext W' s'; exact toC_sweepKB l W' s'

lemma toC_pdSortKB (C : Finset (Fin n)) :
    ∀ (f : ℕ) (W pv : Vec n) (s : KS), (c.pdSortKB C f W pv s).toC = c.pdSortKC C f W pv s
  | 0, _, _, _ => rfl
  | f + 1, W, pv, s => by
    simp only [pdSortKB, pdSortKC, BC.toC_bind, toC_btick]
    congr 1; funext u
    cases (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < pv l)) with
    | none => rfl
    | some l =>
      simp only [BC.toC_bind, toC_btick, toC_fireKB]
      congr 1; funext v; congr 1; funext W' s'; exact toC_pdSortKB C f _ _ _

lemma toC_corrLoopKB (Jl : List (Fin n)) :
    ∀ (f : ℕ) (W pv : Vec n), (c.corrLoopKB Jl f W pv).toC = c.corrLoopKC Jl f W pv
  | 0, _, _ => rfl
  | f + 1, W, pv => by
    simp only [corrLoopKB, corrLoopKC, BC.toC_bind, toC_btick]
    congr 1; funext u
    cases Jl.find? (fun l => decide (0 < pv l)) with
    | none => rfl
    | some l =>
      simp only [BC.toC_bind, toC_btick, toC_corrLoopKB Jl f]

lemma toC_foldTB (J : Finset (Fin n)) (d W pv : Vec n) : (c.foldTB J d W pv).toC = c.foldTC J d W pv := by
  simp only [foldTB, foldTC, BC.toC_bind, toC_btick, toC_gsolveB, BC.toC_pure]
  rfl

lemma toC_affOpKB (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (s : KS) :
    (c.affOpKB J d fc W s).toC = c.affOpKC J d fc W s := by
  simp only [affOpKB, affOpKC, BC.toC_bind, toC_btick]
  congr 1; funext u
  by_cases h1 : ∀ l ∈ J, c.p W l ≤ 0
  · simp only [if_pos h1]; rfl
  · simp only [if_neg h1, BC.toC_bind, toC_btick]
    congr 1; funext v
    by_cases h2 : 0 < c.lev J d W
    · simp only [if_pos h2, BC.toC_bind, toC_btick]
      congr 1; funext w
      by_cases h3 : n < s.fs + J.card
      · simp only [if_pos h3]; rfl
      · simp only [if_neg h3, BC.toC_bind, toC_btick, toC_foldTB, toC_corrLoopKB]
        congr 1; funext t; congr 1; funext x; congr 1; funext r
        cases r with
        | none => rfl
        | some W' => simp only [BC.toC_bind, toC_btick, BC.toC_pure]
    · simp only [if_neg h2, BC.toC_bind, toC_btick, BC.toC_pure]

lemma toC_sortCompKB (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) (s : KS) :
    (c.sortCompKB F C b W s).toC = c.sortCompKC F C b W s := by
  simp only [sortCompKB, sortCompKC, BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs
  · simp only [BC.toC_bind, toC_btick, toC_affOpKB]
  · simp only [BC.toC_bind, toC_btick, toC_pdSortKB]

lemma toC_sortAllKB (F : Fuel) (A : Finset (Fin n)) (b : Vec n) :
    ∀ (l : List (Fin n)) (W : Vec n) (s : KS), (c.sortAllKB F A b l W s).toC = c.sortAllKC F A b l W s
  | [], _, _ => rfl
  | j :: l, W, s => by
    simp only [sortAllKB, sortAllKC, BC.toC_bind, toC_compKB, toC_sortCompKB, toC_bindKB]
    congr 1; funext C; congr 1; funext r; congr 1; funext W' s'; exact toC_sortAllKB F A b l W' s'

lemma toC_chooseJB (A : Finset (Fin n)) (W : Vec n) : (c.chooseJB A W).toC = c.chooseJC A W := rfl

lemma toC_insertAllB (F : Fuel) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n), (c.insertAllB F l A b).toC = c.insertAllC F l A b
  | [], _, _ => rfl
  | j :: l, A, b => by
    simp only [insertAllB, insertAllC, BC.toC_bind, toC_btick, toC_growLoopB]
    congr 1; funext u; congr 1; funext r
    cases r with
    | ok b' => exact toC_insertAllB F l _ b'
    | indef => rfl
    | oof => rfl

lemma toC_enlargeKB (F : Fuel) :
    ∀ (f : ℕ) (A : Finset (Fin n)) (b W : Vec n) (s : KS),
      (c.enlargeKB F f A b W s).toC = c.enlargeKC F f A b W s
  | 0, _, _, _, _ => rfl
  | f + 1, A, b, W, s => by
    simp only [enlargeKB, enlargeKC, BC.toC_bind, toC_chooseJB]
    congr 1; funext oj
    cases oj with
    | none => rfl
    | some j =>
      simp only [BC.toC_bind, toC_btick, toC_fireKB]
      congr 1; funext u; congr 1; funext W₁ s₁
      simp only [BC.toC_bind, toC_btick, toC_growLoopB]
      congr 1; funext v; congr 1; funext g
      cases g with
      | oof => rfl
      | indef => rfl
      | ok b' =>
        simp only [BC.toC_bind, toC_compKB, toC_sortCompKB, toC_bindKB]
        congr 1; funext C; congr 1; funext r; congr 1; funext W' s'; exact toC_enlargeKB F f _ _ _ _

lemma toC_phaseKSB (F : Fuel) (W : Vec n) : (c.phaseKSB F W).toC = c.phaseKSC F W := by
  simp only [phaseKSB, phaseKSC, BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs
  · rfl
  · simp only [BC.toC_bind, toC_sweepKB, toC_bindKB]
    congr 1; funext r; congr 1; funext W₁ s₁
    simp only [BC.toC_bind, toC_btick, toC_insertAllB]
    congr 1; funext v; congr 1; funext g
    cases g with
    | oof => rfl
    | indef => rfl
    | ok b =>
      simp only [BC.toC_bind, toC_sortAllKB, toC_bindKB]
      congr 1; funext r'; congr 1; funext W' s'; exact toC_enlargeKB c F _ _ _ _ _

lemma toC_phaseKB (F : Fuel) (W : Vec n) : (c.phaseKB F W).toC = c.phaseKC F W := by
  simp only [phaseKB, phaseKC, BC.toC_bind, toC_phaseKSB, BC.toC_pure]

end Ctx

section GenericV

variable (phB : Ctx n → Vec n → BC (PO n)) (phC : Ctx n → Vec n → Costed (PO n))
  (hph : ∀ c W, (phB c W).toC = phC c W)
include hph

lemma toC_callLoopGB (c : Ctx n) : ∀ (k : ℕ) (W : Vec n), (callLoopGB phB c k W).toC = callLoopGC phC c k W
  | 0, _ => rfl
  | k + 1, W => by
    simp only [callLoopGB, callLoopGC, BC.toC_bind, hph]
    congr 1; funext r
    cases r with
    | reset W' A => exact toC_callLoopGB c k W'
    | _ => rfl

lemma toC_stepPhGB (F : Fuel) (E : Mat n) (h : Vec n) : (stepPhGB phB F E h).toC = stepPhGC phC F E h := by
  simp only [stepPhGB, stepPhGC, BC.toC_bind, toC_btick]
  congr 1; funext u
  rcases choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1]; rfl
    · simp only [if_neg h1, BC.toC_bind, toC_btick]
      congr 1; funext v
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_pos h2]; rfl
      · simp only [if_neg h2, BC.toC_bind, toC_callLoopGB phB phC hph]
        congr 1; funext r
        cases r with
        | ok W ε => simp only [BC.toC_bind, toC_btick, BC.toC_pure]
        | rej => rfl
        | oof => rfl

lemma toC_loopPhGB (F : Fuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n), (loopPhGB phB F f E h).toC = loopPhGC phC F f E h
  | 0, _, _ => rfl
  | f + 1, E, h => by
    simp only [loopPhGB, loopPhGC, BC.toC_bind, toC_stepPhGB phB phC hph]
    congr 1; funext s
    cases s with
    | next M => simp only [BC.toC_bind, toC_btick, toC_loopPhGB F f]
    | _ => rfl

lemma toC_descendPhGB (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhGB phB F U h₀ fuel).toC = descendPhGC phC F U h₀ fuel := by
  simp only [descendPhGB, descendPhGC, BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs
  · rfl
  · exact toC_loopPhGB phB phC hph F fuel _ _

lemma toC_callLoopLGB (c : Ctx n) :
    ∀ (k N : ℕ) (W : Vec n), (callLoopLGB phB c k N W).toC = callLoopLGC phC c k N W
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | k + 1, N + 1, W => by
    simp only [callLoopLGB, callLoopLGC, BC.toC_bind, toC_btick, hph]
    congr 1; funext u; congr 1; funext r
    cases r with
    | reset W' A => simp only [BC.toC_bind, toC_callLoopLGB c k N W', BC.toC_pure]
    | _ => rfl

lemma toC_stepPhLGB (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) :
    (stepPhLGB phB F E h N).toC = stepPhLGC phC F E h N := by
  simp only [stepPhLGB, stepPhLGC, BC.toC_bind, toC_btick]
  congr 1; funext u
  rcases choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1]; rfl
    · simp only [if_neg h1, BC.toC_bind, toC_btick]
      congr 1; funext v
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_pos h2]; rfl
      · simp only [if_neg h2, BC.toC_bind, toC_callLoopLGB phB phC hph]
        congr 1; funext r
        rcases r with ⟨_ | _ | _, m⟩
        · simp only [BC.toC_bind, toC_btick, BC.toC_pure]
        · rfl
        · rfl

lemma toC_loopPhLGB (F : Fuel) :
    ∀ (f : ℕ) (E : Mat n) (h : Vec n) (N : ℕ), (loopPhLGB phB F f E h N).toC = loopPhLGC phC F f E h N
  | 0, _, _, _ => rfl
  | f + 1, E, h, N => by
    simp only [loopPhLGB, loopPhLGC, BC.toC_bind, toC_stepPhLGB phB phC hph]
    congr 1; funext s
    rcases s with ⟨_ | _ | M | _, m⟩
    · rfl
    · rfl
    · simp only [BC.toC_bind, toC_btick, toC_loopPhLGB F f, BC.toC_pure]
    · rfl

lemma toC_descendPhLRunGB (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhLRunGB phB F U h₀ fuel N).toC = descendPhLRunGC phC F U h₀ fuel N := by
  simp only [descendPhLRunGB, descendPhLRunGC, BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs
  · rfl
  · exact toC_loopPhLGB phB phC hph F fuel _ _ _

end GenericV

/-- **Same program as PCOST's `descendPhKC`** (value and operation count). -/
theorem descendPhKB_toC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhKB F U h₀ fuel).toC = descendPhKC F U h₀ fuel :=
  toC_descendPhGB _ _ (fun c W => c.toC_phaseKB F W) F U h₀ fuel

/-- **Same program as PCOST's `descendPhKLC`** (value and operation count). -/
theorem descendPhKLB_toC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhKLB F U h₀ fuel N).toC = descendPhKLC F U h₀ fuel N := by
  simp only [descendPhKLB, descendPhKLC, BC.toC_bind,
    toC_descendPhLRunGB _ _ (fun c W => c.toC_phaseKB F W), BC.toC_pure]

/-- The value of the bit-costed run is `descendPhK`. -/
theorem descendPhKB_val (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhKB F U h₀ fuel).val = descendPhK F U h₀ fuel := by
  rw [← BC.toC_val, descendPhKB_toC, descendPhKC_val]

/-- The value of the bit-costed run is `descendPhKL`. -/
theorem descendPhKLB_val (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhKLB F U h₀ fuel N).val = descendPhKL F U h₀ fuel N := by
  rw [← BC.toC_val, descendPhKLB_toC, descendPhKLC_val]

end QuiverMutation.SimpleDesc.Phase
