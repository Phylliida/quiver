import QuiverMutation.SimpleDesc.EvictRule
import QuiverMutation.SimpleDesc.PhaseCostDefs
import QuiverMutation.SimpleDesc.EvictCoordCost

/-!
# LEVICT step 5 as a costed oracle: interface (`LEVICT-PROOF.md` §6, §8.1 "step 5")

* `bulkJ`: the value of step 5 (`Evict.sortJ`) **before** its height check: the bulk endpoint of the PD positive
  play (`corrLoop`), or the pre-check result of PHASE's affine operation (rounded fold with corrections, or the
  reflection fallback); `sortJ_eq_bulk` expresses `sortJ` through it (the height check and the replay of Lemma 2.3
  are done by the caller).
* `BlkOK`: the data the caller maintains for the block (§8.1): the block as a list, resident-neighbour lists and the
  current pairings.
* `msortC`: a costed merge sort of rational lists with `≤ 2 r ⌈log₂ r⌉` steps (`msortC_cost`), used for the
  comparison sort of the affine folds.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### The reference value -/

/-- **Step 5 before the height check**: on an affine component (growth vector null on `C`) nothing if `p_C ≤ 0`,
the rounded fold with corrections if the level is positive, the reflection fallback otherwise; on a PD component
the endpoint of the unchecked positive play. -/
def bulkJ (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) : Option (Vec n) :=
  if ∀ l ∈ C, gb c.G b l = 0 then
    if ∀ l ∈ C, c.p W l ≤ 0 then some W
    else if 0 < c.lev C (Ctx.marks C b) W then c.corrLoop C F.corr (W + c.foldT C (Ctx.marks C b) W)
    else some (c.reflW C (Ctx.marks C b) W)
  else c.corrLoop C F.pd W

/-- `sortJ` through its bulk value: affine — the height check of the bulk value (no check if `p_C ≤ 0`); PD — the
bulk endpoint if it passes the check, else the replay `F.rep` (`Ctx.pdSort` for the default `Rep.least`). -/
theorem sortJ_eq_bulk (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) :
    sortJ c F C b W =
      if ∀ l ∈ C, gb c.G b l = 0 then
        (if ∀ l ∈ C, c.p W l ≤ 0 then .cont W
         else match bulkJ c F C b W with
          | none => .oof
          | some W' => c.chk W')
      else match bulkJ c F C b W with
        | none => .oof
        | some W' => match hcheck c.H (c.ht W') with
          | .cont => .cont W'
          | _ => F.rep.f n c C F.pd W := by
  unfold sortJ bulkJ
  by_cases haff : ∀ l ∈ C, gb c.G b l = 0
  · simp only [if_pos haff]
    unfold Ctx.affOp
    by_cases h0 : ∀ l ∈ C, c.p W l ≤ 0
    · simp only [if_pos h0]
    · simp only [if_neg h0]
      by_cases hL : 0 < c.lev C (Ctx.marks C b) W
      · simp only [if_pos hL]
        cases c.corrLoop C F.corr (W + c.foldT C (Ctx.marks C b) W) <;> rfl
      · simp only [if_neg hL]; rfl
  · simp only [if_neg haff]
    unfold pdEvR
    rcases c.corrLoop C F.pd W with _ | W'
    · rfl
    · simp only
      cases hcheck c.H (c.ht W') <;> rfl

/-! ### The maintained data of a block -/

/-- **The data of the block maintained by the caller** (§8.1): `Cl` lists `C` without repetition; `nb j` lists the
neighbours of `j ∈ C` inside `C` (`G_{jl} ≠ 0`); `pv` holds the current pairings on `C`. -/
structure BlkOK (c : Ctx n) (C : Finset (Fin n)) (W : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) : Prop where
  nodup : Cl.Nodup
  mem : ∀ l, l ∈ Cl ↔ l ∈ C
  nbr : ∀ j ∈ C, ∀ l, l ∈ nb j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0)
  nbNodup : ∀ j ∈ C, (nb j).Nodup
  pv : ∀ j ∈ C, pv j = c.p W j

/-! ### A costed merge sort -/

/-- **Merge sort** (split `r` steps, then the merges of `EvictCoord.mergeC`). -/
def msortC (l : List ℚ) : Costed (List ℚ) :=
  if h : l.length < 2 then pure l
  else do
    tick l.length
    let a ← msortC (l.take (l.length / 2))
    let b ← msortC (l.drop (l.length / 2))
    mergeC a b
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

lemma msortC_eq (l : List ℚ) : msortC l =
    if l.length < 2 then pure l
    else (do
      tick l.length
      let a ← msortC (l.take (l.length / 2))
      let b ← msortC (l.drop (l.length / 2))
      mergeC a b) := by
  rw [msortC]; simp only [dite_eq_ite]

lemma msortC_spec : ∀ (N : ℕ) (l : List ℚ), l.length ≤ N →
    (msortC l).val.Perm l ∧ (msortC l).val.Pairwise (· ≤ ·)
  | 0, l, hl => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), msortC_eq]; simp
  | N + 1, l, hl => by
    rw [msortC_eq]
    split_ifs with h
    · simp only [val_pure, List.Perm.refl, true_and]
      match l, h with
      | [], _ => simp
      | [a], _ => simp
    · simp only [val_bind, val_tick, mergeC, val_pure]
      have h1 := msortC_spec N (l.take (l.length / 2)) (by simp only [List.length_take]; omega)
      have h2 := msortC_spec N (l.drop (l.length / 2)) (by simp only [List.length_drop]; omega)
      refine ⟨?_, List.Pairwise.merge (r := (· ≤ ·)) h1.2 h2.2⟩
      refine (List.merge_perm_append _).trans ?_
      refine ((h1.1.append h2.1)).trans ?_
      rw [List.take_append_drop]

/-- The merge sort returns a sorted permutation. -/
lemma msortC_perm (l : List ℚ) : (msortC l).val.Perm l := (msortC_spec _ l le_rfl).1

lemma msortC_sorted (l : List ℚ) : (msortC l).val.Pairwise (· ≤ ·) := (msortC_spec _ l le_rfl).2

/-- The merge sort of `List.ofFn f` is `f` sorted. -/
lemma msortC_ofFn {r : ℕ} (f : Fin r → ℚ) : (msortC (List.ofFn f)).val = List.ofFn (f ∘ Tuple.sort f) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (msortC_sorted _) ?_ ?_
  · rw [List.pairwise_ofFn]; intro i j hij; exact Tuple.monotone_sort f hij.le
  · exact (msortC_perm _).trans ((Tuple.sort f).ofFn_comp_perm f).symm

lemma msortC_cost_aux : ∀ (N : ℕ) (l : List ℚ), l.length ≤ N →
    (msortC l).cost ≤ 2 * l.length * Nat.clog 2 l.length
  | 0, l, hl => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), msortC_eq]; simp
  | N + 1, l, hl => by
    rw [msortC_eq]
    split_ifs with h
    · simp
    · simp only [cost_bind, cost_tick, val_tick, mergeC, cost_pure]
      set r := l.length with hr
      have hA := msortC_cost_aux N (l.take (r / 2)) (by simp only [List.length_take]; omega)
      have hB := msortC_cost_aux N (l.drop (r / 2)) (by simp only [List.length_drop]; omega)
      have la : (l.take (r / 2)).length = r / 2 := by simp only [List.length_take]; omega
      have lb : (l.drop (r / 2)).length = r - r / 2 := by simp only [List.length_drop]; rfl
      rw [la] at hA; rw [lb] at hB
      have pa := (msortC_perm (l.take (r / 2))).length_eq
      have pb := (msortC_perm (l.drop (r / 2))).length_eq
      rw [la] at pa; rw [lb] at pb
      rw [pa, pb]
      have hc : Nat.clog 2 r = Nat.clog 2 ((r + 2 - 1) / 2) + 1 := Nat.clog_of_two_le (by norm_num) (by omega)
      have e1 : (r + 2 - 1) / 2 = r - r / 2 := by omega
      rw [e1] at hc
      have m1 : Nat.clog 2 (r / 2) ≤ Nat.clog 2 (r - r / 2) := Nat.clog_mono_right 2 (by omega)
      set K := Nat.clog 2 (r - r / 2)
      have hA' : (msortC (l.take (r / 2))).cost ≤ 2 * (r / 2) * K :=
        hA.trans (Nat.mul_le_mul_left _ m1)
      have : r / 2 + (r - r / 2) = r := by omega
      rw [hc]
      nlinarith

/-- `⌈log₂ r⌉ ≤ ⌊log₂ r⌋ + 1`. -/
lemma clog_le_log_succ (r : ℕ) : Nat.clog 2 r ≤ Nat.log 2 r + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) r).le

/-- **Merge sort cost**: `≤ 2 r (⌊log₂ r⌋ + 1)`. -/
theorem msortC_cost (l : List ℚ) : (msortC l).cost ≤ 2 * l.length * (Nat.log 2 l.length + 1) :=
  (msortC_cost_aux _ l le_rfl).trans (Nat.mul_le_mul_left _ (clog_le_log_succ _))

end QuiverMutation.SimpleDesc.EvictSort5
