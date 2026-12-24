import QuiverMutation.SimpleDesc.EvictCoordAff
import QuiverMutation.DecideCost

/-!
# LEVICT coordinate sorts, part 6: operation counts (`LEVICT-PROOF.md` §8.1, Lemma 6.5)

Cost model: `Costed` with the tick method of `DecideCost.lean` (unit cost per arithmetic operation, comparison or
list step; a `tick k` is placed next to a computation that takes at most `k` steps when done naively).

* `mergeC` (merge two sorted lists, `|l₁| + |l₂|` steps), `mergeAllC` (fold of merges: at most
  `#pieces · total length` steps), `runsOf` (cut a list at its descents; `runs_length`: at most `1 + #descents`
  pieces).
* `sortRunsC`: sort a list by merging its nondecreasing runs; `sortRunsC_val` (the sorted permutation),
  `sortRunsC_cost` (`≤ (1 + #descents + 1) · length`).
* `A_m` step 5 (`stepA`): coordinates by running sums (`suffixC`, `m + 1` steps) and the run merge;
  `stepA_val` (= the coordinates sorted, i.e. `λ'` of `coordA`), `stepA_cost` (`≤ (m + 1)(3 + #{i : p_i > 0})`),
  and with **Lemma 6.5** (`pos_count_le`: after the entrant's firing at most four positive entries)
  `≤ 7(m + 1)`.
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine Phase UGFinite QuiverMutation.Costed

set_option linter.unusedSectionVars false

/-! ### Merging sorted lists -/

/-- Merge two lists (`|l₁| + |l₂|` comparisons and list steps). -/
def mergeC (l₁ l₂ : List ℚ) : Costed (List ℚ) := do
  tick (l₁.length + l₂.length)
  pure (List.merge l₁ l₂ (fun a b => decide (a ≤ b)))

/-- Merge a list of lists, right to left. -/
def mergeAllC : List (List ℚ) → Costed (List ℚ)
  | [] => pure []
  | r :: rs => do
    let m ← mergeAllC rs
    mergeC r m

lemma mergeAllC_perm : ∀ rs : List (List ℚ), (mergeAllC rs).val.Perm rs.flatten
  | [] => by simp [mergeAllC]
  | r :: rs => by
    simp only [mergeAllC, mergeC, val_bind, val_tick, val_pure, List.flatten_cons]
    exact List.Perm.trans (List.merge_perm_append _) (List.Perm.append_left r (mergeAllC_perm rs))

lemma mergeAllC_sorted : ∀ rs : List (List ℚ), (∀ r ∈ rs, r.Pairwise (· ≤ ·)) →
    (mergeAllC rs).val.Pairwise (· ≤ ·)
  | [] => by simp [mergeAllC]
  | r :: rs => fun h => by
    simp only [mergeAllC, mergeC, val_bind, val_tick, val_pure]
    exact List.Pairwise.merge (r := (· ≤ ·)) (h r (by simp))
      (mergeAllC_sorted rs fun r' hr' => h r' (by simp [hr']))

lemma mergeAllC_length (rs : List (List ℚ)) : (mergeAllC rs).val.length = rs.flatten.length :=
  (mergeAllC_perm rs).length_eq

lemma mergeAllC_cost : ∀ rs : List (List ℚ), (mergeAllC rs).cost ≤ rs.length * rs.flatten.length
  | [] => by simp [mergeAllC]
  | r :: rs => by
    simp only [mergeAllC, mergeC, cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure,
      List.flatten_cons, List.length_cons, List.length_append, mergeAllC_length]
    have := mergeAllC_cost rs
    have h2 : rs.length * rs.flatten.length ≤ rs.length * (r.length + rs.flatten.length) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    nlinarith

/-! ### Runs -/

/-- Cut a list at its descents into maximal nondecreasing runs. -/
def runsOf : List ℚ → List (List ℚ)
  | [] => []
  | [a] => [[a]]
  | a :: b :: l =>
    if a ≤ b then
      match runsOf (b :: l) with
      | r :: rs => (a :: r) :: rs
      | [] => [[a]]
    else [a] :: runsOf (b :: l)

/-- The number of descents `l_i > l_{i+1}`. -/
def desc : List ℚ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if b < a then 1 else 0) + desc (b :: l)

lemma runsOf_spec : ∀ l : List ℚ, (runsOf l).flatten = l ∧ (∀ r ∈ runsOf l, r.Pairwise (· ≤ ·)) ∧
    (runsOf l).length ≤ 1 + desc l ∧ (∀ b l', l = b :: l' → ∃ r rs, runsOf l = (b :: r) :: rs)
  | [] => by simp [runsOf, desc]
  | [a] => by simp [runsOf, desc]
  | a :: b :: l => by
    obtain ⟨h1, h2, h3, h4⟩ := runsOf_spec (b :: l)
    obtain ⟨r, rs, hr⟩ := h4 b l rfl
    by_cases hab : a ≤ b
    · simp only [runsOf, if_pos hab, hr]
      rw [hr] at h1 h2 h3
      refine ⟨by simpa using h1, ?_, ?_, fun b' l' h => ⟨b :: r, rs, by cases h; rfl⟩⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · have hbr := h2 (b :: r) (by simp)
          refine List.pairwise_cons.2 ⟨fun x hx => ?_, hbr⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hab
          · exact hab.trans (List.rel_of_pairwise_cons hbr hx)
        · exact h2 r' (by simp [hr'])
      · simp only [List.length_cons, desc, if_neg (not_lt.2 hab)] at h3 ⊢; omega
    · simp only [runsOf, if_neg hab]
      refine ⟨by simp [h1], ?_, ?_, fun b' l' h => ⟨[], runsOf (b :: l), by cases h; rfl⟩⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · simp
        · exact h2 r' hr'
      · simp only [List.length_cons, desc, if_pos (not_le.1 hab)]; omega

/-- Cutting into runs: one step per element. -/
def runsC (l : List ℚ) : Costed (List (List ℚ)) := do
  tick l.length
  pure (runsOf l)

/-- Sort by merging the runs. -/
def sortRunsC (l : List ℚ) : Costed (List ℚ) := do
  let rs ← runsC l
  mergeAllC rs

lemma sortRunsC_perm (l : List ℚ) : (sortRunsC l).val.Perm l := by
  simp only [sortRunsC, runsC, val_bind, val_tick, val_pure]
  have := mergeAllC_perm (runsOf l)
  rwa [(runsOf_spec l).1] at this

lemma sortRunsC_sorted (l : List ℚ) : (sortRunsC l).val.Pairwise (· ≤ ·) := by
  simp only [sortRunsC, runsC, val_bind, val_tick, val_pure]
  exact mergeAllC_sorted _ (runsOf_spec l).2.1

lemma sortRunsC_cost (l : List ℚ) : (sortRunsC l).cost ≤ (2 + desc l) * l.length := by
  simp only [sortRunsC, runsC, cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure]
  have h1 := mergeAllC_cost (runsOf l)
  obtain ⟨hf, -, hl, -⟩ := runsOf_spec l
  rw [hf] at h1
  have : (runsOf l).length * l.length ≤ (1 + desc l) * l.length := Nat.mul_le_mul_right _ hl
  nlinarith

/-- The run merge returns the sorted coordinates. -/
lemma sortRunsC_ofFn {r : ℕ} (f : Fin r → ℚ) : (sortRunsC (List.ofFn f)).val = List.ofFn (f ∘ Tuple.sort f) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (sortRunsC_sorted _) ?_ ?_
  · rw [List.pairwise_ofFn]; intro i j hij; exact Tuple.monotone_sort f hij.le
  · exact (sortRunsC_perm _).trans ((Tuple.sort f).ofFn_comp_perm f).symm

/-- Descents of `List.ofFn f`. -/
lemma desc_ofFn : ∀ {m : ℕ} (f : Fin (m + 1) → ℚ),
    desc (List.ofFn f) = (univ.filter fun i : Fin m => f i.succ < f i.castSucc).card
  | 0, f => by simp [desc]
  | m + 1, f => by
    have ih := desc_ofFn (fun i : Fin (m + 1) => f i.succ)
    have e : List.ofFn f = f 0 :: List.ofFn (fun i : Fin (m + 1) => f i.succ) := List.ofFn_succ
    have e2 : List.ofFn (fun i : Fin (m + 1) => f i.succ) = f (0 : Fin (m + 1)).succ ::
        List.ofFn (fun i : Fin m => f i.succ.succ) := List.ofFn_succ
    rw [e, e2, desc, ← e2, ih, card_filter, card_filter, Fin.sum_univ_succ (n := m)]
    congr 1

/-! ### `A_m` step 5 -/

/-- Suffix sums `[Σ_{j ≥ 0} a_j, Σ_{j ≥ 1} a_j, …, 0]` (one addition per entry). -/
def suffix : List ℚ → List ℚ
  | [] => [0]
  | a :: l => (a + (suffix l).headD 0) :: suffix l

lemma suffix_ofFn : ∀ {m : ℕ} (q : Fin m → ℚ),
    suffix (List.ofFn q) = List.ofFn (fun t : Fin (m + 1) => ∑ j : Fin m, if t.val ≤ j.val then q j else 0)
  | 0, q => by simp [suffix]
  | m + 1, q => by
    rw [List.ofFn_succ, suffix, suffix_ofFn (fun i : Fin m => q i.succ), List.ofFn_succ (n := m + 1)]
    congr 1
    · rw [List.ofFn_succ, List.headD_cons, Fin.sum_univ_succ]
      simp
    · congr 1; funext t
      rw [Fin.sum_univ_succ]; simp [Fin.val_succ]

/-- **`A_m` step 5**: coordinates by running sums (`m + 1` steps), then the run merge. -/
def stepA (m : ℕ) (p : Fin m → ℤ) : Costed (List ℚ) := do
  tick (m + 1)
  sortRunsC (suffix (List.ofFn fun j => (p j : ℚ)))

lemma suffix_lamA (m : ℕ) (p : Fin m → ℤ) :
    suffix (List.ofFn fun j => (p j : ℚ)) = List.ofFn (lamOf (ωA m) p) := by
  rw [suffix_ofFn]; congr 1; funext t
  simp only [lamOf, Finset.sum_apply, Pi.smul_apply, ωA, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The step-5 procedure for `A_m` returns `λ'` (the coordinates sorted), as `coordA`. -/
theorem stepA_val (m : ℕ) (p : Fin m → ℤ) :
    (stepA m p).val = List.ofFn (lamOf (ωA m) p ∘ Tuple.sort (lamOf (ωA m) p)) := by
  simp only [stepA, val_bind, val_tick]
  rw [suffix_lamA, sortRunsC_ofFn]

/-- Descents of the `A_m` coordinates are the positive entries of `p`. -/
lemma desc_lamA (m : ℕ) (p : Fin m → ℤ) :
    desc (List.ofFn (lamOf (ωA m) p)) = (univ.filter fun i => 0 < p i).card := by
  rw [desc_ofFn]
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  have := congrFun (coord_lamOf (coweight_A m) p) i
  simp only [Model.coord, ofZ, aZ, Pi.zero_apply, add_zero, castF] at this
  rw [castZ_ss, dot_ss] at this
  constructor
  · intro h; exact_mod_cast (show (0 : ℚ) < p i by linarith)
  · intro h; have : (0 : ℚ) < p i := by exact_mod_cast h
    linarith

/-- **Operation count of `A_m` step 5**: `≤ (m + 1)(3 + #{i : p_i > 0})`. -/
theorem stepA_cost (m : ℕ) (p : Fin m → ℤ) :
    (stepA m p).cost ≤ (m + 1) * (3 + (univ.filter fun i => 0 < p i).card) := by
  simp only [stepA, cost_bind, cost_tick]
  rw [suffix_lamA]
  have h := sortRunsC_cost (List.ofFn (lamOf (ωA m) p))
  rw [desc_lamA, List.length_ofFn] at h
  nlinarith

/-- **Lemma 6.5.** If `q ≤ 0` off `x` and `x` has at most four neighbours, then after firing `x` at most four
entries are positive (`x` is fired with a positive amount). -/
lemma pos_count_le {J : Type*} [Fintype J] [DecidableEq J] {G : Matrix J J ℤ} (hG : GCM G) {q : J → ℤ} {x : J}
    (hx : 0 < q x) (hq : ∀ j, j ≠ x → q j ≤ 0) (hnb : (univ.filter fun j => j ≠ x ∧ G j x ≠ 0).card ≤ 4) :
    (univ.filter fun j => 0 < fireG G q x j).card ≤ 4 := by
  refine le_trans (card_le_card fun j hj => ?_) hnb
  simp only [mem_filter, mem_univ, true_and, fireG, smul_eq_mul] at hj ⊢
  by_cases hjx : j = x
  · subst hjx; rw [hG.diag] at hj; exfalso; linarith
  · refine ⟨hjx, fun h0 => ?_⟩
    rw [h0, zero_mul, sub_zero] at hj
    exact absurd (hq j hjx) (not_le.2 hj)

/-- `A_m` step 5 after the entrant's firing: `≤ 7(m + 1)` steps. -/
theorem stepA_cost_entrant (m : ℕ) {q : Fin m → ℤ} {x : Fin m} (hx : 0 < q x) (hq : ∀ j, j ≠ x → q j ≤ 0)
    (hnb : (univ.filter fun j => j ≠ x ∧ gramZ (aZ m) j x ≠ 0).card ≤ 4) :
    (stepA m (fireG (gramZ (aZ m)) q x)).cost ≤ 7 * (m + 1) := by
  have h1 := stepA_cost m (fireG (gramZ (aZ m)) q x)
  have h2 := pos_count_le (gcm_A m) hx hq hnb
  nlinarith

end QuiverMutation.SimpleDesc.EvictCoord
