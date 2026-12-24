import QuiverMutation.SimpleDesc.EvictCoordCost

/-!
# LEVICT coordinate sorts, part 8: operation count of the `D_m` step 5 (`LEVICT-PROOF.md` §8.1)

The `D` signed sort needs the absolute values of the coordinates sorted. Each nondecreasing run of `λ`, split at
`0`, gives two monotone lists of `−|λ_i|` (the negative part as it is, the nonnegative part reversed); merging these
`≤ 2R` lists costs `≤ 2R·r` (`R` = number of runs). `stepD_val`: the result is `−|λ|` sorted increasingly (the
list `s` of `dsort`); `stepD_cost`: `≤ (2 + 2(1 + #descents))·r`; `desc_lamD`: the descents of the `D`
coordinates are positive entries of `p` (so at most four after the entrant's firing, Lemma 6.5).
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine QuiverMutation.Costed

set_option linter.unusedSectionVars false

/-- `−|x|`. -/
def negAbs (x : ℚ) : ℚ := -|x|

/-- The two monotone pieces of `−|·|` on a run. -/
def absPieces (r : List ℚ) : List (List ℚ) :=
  [(r.filter fun x => x < 0).map negAbs, ((r.filter fun x => 0 ≤ x).map negAbs).reverse]

lemma absPieces_sorted {r : List ℚ} (hr : r.Pairwise (· ≤ ·)) : ∀ s ∈ absPieces r, s.Pairwise (· ≤ ·) := by
  intro s hs
  simp only [absPieces, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [List.pairwise_map]
    refine (hr.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    simp only [negAbs, abs_of_neg hx.2, abs_of_neg hy.2, neg_neg]; exact hxy
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (hr.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    simp only [negAbs, abs_of_nonneg hx.2, abs_of_nonneg hy.2]; linarith

lemma absPieces_perm (r : List ℚ) : (absPieces r).flatten.Perm (r.map negAbs) := by
  simp only [absPieces, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ((List.reverse_perm _).append_left _).trans ?_
  rw [← List.map_append]
  refine List.Perm.map _ ?_
  have := List.filter_append_perm (fun x : ℚ => decide (x < 0)) r
  refine List.Perm.trans (List.Perm.of_eq ?_) this
  congr 1
  exact List.filter_congr fun x _ => by by_cases h : x < 0 <;> simp [h, not_lt.1]

/-- **`D_m` step 5 (sorting part)**: runs, split at `0`, merge (`r` steps for the runs, `r` for splitting). -/
def stepDC (X : List ℚ) : Costed (List ℚ) := do
  let rs ← runsC X
  tick X.length
  mergeAllC (rs.flatMap absPieces)

/-- The result is `−|λ|` sorted increasingly. -/
theorem stepDC_val {r : ℕ} (l : Fin r → ℚ) :
    (stepDC (List.ofFn l)).val = List.ofFn ((fun t => -|l t|) ∘ Tuple.sort fun t => -|l t|) := by
  obtain ⟨hf, hsr, -, -⟩ := runsOf_spec (List.ofFn l)
  have hval : (stepDC (List.ofFn l)).val = (mergeAllC ((runsOf (List.ofFn l)).flatMap absPieces)).val := by
    simp only [stepDC, runsC, val_bind, val_tick, val_pure]
  rw [hval]
  refine List.Perm.eq_of_pairwise' (r := fun x y : ℚ => x ≤ y) (mergeAllC_sorted _ fun s hs => ?_) ?_ ?_
  · obtain ⟨r', hr', hs⟩ := List.mem_flatMap.1 hs
    exact absPieces_sorted (hsr r' hr') s hs
  · rw [List.pairwise_ofFn]; intro i j hij; exact Tuple.monotone_sort _ hij.le
  · refine (mergeAllC_perm _).trans ?_
    have h1 : ((runsOf (List.ofFn l)).flatMap absPieces).flatten.Perm ((runsOf (List.ofFn l)).flatten.map negAbs) := by
      generalize runsOf (List.ofFn l) = rs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, List.map_append]
        exact (absPieces_perm r).append ih
    refine h1.trans ?_
    rw [hf, List.map_ofFn]
    exact ((Tuple.sort _).ofFn_comp_perm _).symm

/-- **Operation count of the `D_m` sorting step**: `≤ (2 + 2(1 + #descents))·r`. -/
theorem stepDC_cost (X : List ℚ) : (stepDC X).cost ≤ (4 + 2 * desc X) * X.length := by
  obtain ⟨hf, -, hl, -⟩ := runsOf_spec X
  have hcost : (stepDC X).cost = X.length + (X.length + (mergeAllC ((runsOf X).flatMap absPieces)).cost) := by
    simp only [stepDC, runsC, cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure]; ring
  rw [hcost]
  have h1 := mergeAllC_cost ((runsOf X).flatMap absPieces)
  have h2 : ((runsOf X).flatMap absPieces).length = 2 * (runsOf X).length := by
    generalize runsOf X = rs
    induction rs with
    | nil => simp
    | cons r rs ih => simp only [List.flatMap_cons, List.length_append, ih, absPieces]; simp; ring
  have h3 : ((runsOf X).flatMap absPieces).flatten.length = X.length := by
    have : ((runsOf X).flatMap absPieces).flatten.Perm ((runsOf X).flatten.map negAbs) := by
      generalize runsOf X = rs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, List.map_append]
        exact (absPieces_perm r).append ih
    rw [this.length_eq, List.length_map, hf]
  rw [h2, h3] at h1
  have : 2 * (runsOf X).length * X.length ≤ 2 * (1 + desc X) * X.length :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- Descents of the `D_{k+2}` coordinates are positive entries of `p`. -/
lemma desc_lamD (k : ℕ) (p : Fin (k + 2) → ℤ) :
    desc (List.ofFn (lamOf (ωD k) p)) ≤ (univ.filter fun i => 0 < p i).card := by
  rw [desc_ofFn]
  refine card_le_card_of_injOn (fun i : Fin (k + 1) => i.castSucc) ?_ ?_
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    have := congrFun (coord_lamOf (coweight_D k) p) i.castSucc
    simp only [Model.coord, ofZ, Pi.zero_apply, add_zero, castF] at this
    rw [castD, dif_pos (by simp; omega), dot_ss] at this
    have e : (⟨i.castSucc.val + 1, by simp; omega⟩ : Fin (k + 2)) = i.succ := Fin.ext (by simp)
    rw [e] at this
    exact_mod_cast (show (0 : ℚ) < p i.castSucc by linarith)
  · intro a _ b _ h; exact Fin.castSucc_injective _ h


/-- **`D_m` step 5 after the entrant's firing** (`m = k + 2`; Lemma 6.5: at most four positive entries): the
sorting step takes at most `12 m` steps. -/
theorem stepDC_cost_entrant (k : ℕ) {q : Fin (k + 2) → ℤ} {x : Fin (k + 2)} (hx : 0 < q x)
    (hq : ∀ j, j ≠ x → q j ≤ 0) (hnb : (univ.filter fun j => j ≠ x ∧ gramZ (dZ k) j x ≠ 0).card ≤ 4) :
    (stepDC (List.ofFn (lamOf (ωD k) (fireG (gramZ (dZ k)) q x)))).cost ≤ 12 * (k + 2) := by
  have h1 := stepDC_cost (List.ofFn (lamOf (ωD k) (fireG (gramZ (dZ k)) q x)))
  have h2 := desc_lamD k (fireG (gramZ (dZ k)) q x)
  have h3 := pos_count_le (gcm_D k) hx hq hnb
  rw [List.length_ofFn] at h1
  nlinarith

end QuiverMutation.SimpleDesc.EvictCoord
