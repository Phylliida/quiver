import QuiverMutation.SimpleDesc.EvictCoordBucket

/-!
# LEVICT step 5: the bucket merge for `D̃` (`LEVICT-PROOF.md` Lemma 8.1, `D̃` case)

Input: the scaled coordinates `X = λ/L`. With nearest integers `k_i = round X_i` the residuals
`ρ_i = X_i − k_i ∈ [−½, ½)` are needed sorted by decreasing `|ρ_i|`. Within one nondecreasing run of `X` the
entries with a common `k` are contiguous with increasing `ρ`; split at `ρ = 0`, the part with `ρ < 0` has
increasing `−|ρ|`, the part with `ρ ≥ 0` decreasing `−|ρ|`. We encode both parts as inputs of the `Ã` bucket
merge (`EvictCoord.bucketAux`): the key `dkey x = x + ½` (if `ρ < 0`) or `½ − x` (if `ρ ≥ 0`) has integer part
`±k` and fractional part `½ − |ρ|`; per run the two pieces `[ρ<0 part ↦ x + ½, (ρ≥0 part ↦ ½ − x) reversed]` are
sorted.

* `frac_dkey`: `frac (dkey x) = ½ − |x − round x|`;
* `dtBucketC_val`: the result is a sorted permutation of `X ↦ ½ − |X − round X|`;
* `dtBucketC_cost`: `≤ (4 + 4R)|X| + (2R + 1)(B + 1)` with `R = 1 + #descents`, `B = Σ lv (dkey X_i)`;
* `dtBucketC_cost_small`: `≤ 230 M + 11` with at most four descents and `Σ|X_i| ≤ 16M`, `|X| ≤ M`.
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset QuiverMutation.Costed

set_option linter.unusedSectionVars false

/-- Residual to the nearest integer (ties up). -/
def rres (x : ℚ) : ℚ := x - round x

lemma rres_bounds (x : ℚ) : -(1 / 2) ≤ rres x ∧ rres x < 1 / 2 := by
  unfold rres
  rw [round_eq]
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

lemma abs_rres_le (x : ℚ) : |rres x| ≤ 1 / 2 := by
  have := rres_bounds x
  rw [abs_le]; constructor <;> linarith

/-- The bucket key of an entry. -/
def dkey (x : ℚ) : ℚ := if rres x < 0 then x + 1 / 2 else 1 / 2 - x

lemma frac_dkey (x : ℚ) : frac (dkey x) = 1 / 2 - |rres x| := by
  have hb := rres_bounds x
  unfold dkey frac
  split_ifs with h
  · rw [abs_of_neg h]
    have e : ⌊x + 1 / 2⌋ = round x := (round_eq x).symm
    rw [e]; unfold rres at h ⊢; ring
  · rw [abs_of_nonneg (not_lt.1 h)]
    have e : ⌊1 / 2 - x⌋ = -round x := by
      rw [Int.floor_eq_iff]
      unfold rres at hb h
      push_cast
      constructor <;> linarith
    rw [e]; unfold rres; push_cast; ring

lemma lv_le_abs (y : ℚ) : (lv y : ℚ) ≤ |y| + 1 := by
  have e : (lv y : ℚ) = |((⌊y⌋ : ℤ) : ℚ)| := by simp [lv, Nat.cast_natAbs]
  rw [e]
  exact abs_le.2 ⟨by linarith [neg_abs_le y, Int.lt_floor_add_one y],
    by linarith [le_abs_self y, Int.floor_le y]⟩

lemma lv_dkey_le (x : ℚ) : (lv (dkey x) : ℚ) ≤ |x| + 3 / 2 := by
  have h := lv_le_abs (dkey x)
  have h2 : |dkey x| ≤ |x| + 1 / 2 := by
    unfold dkey
    split_ifs
    · exact (abs_add_le _ _).trans (by norm_num)
    · rw [show 1 / 2 - x = -x + 1 / 2 by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; norm_num)
  linarith

/-- The two sorted pieces (keys) of one run. -/
def dtPieces (r : List ℚ) : List (List ℚ) :=
  [(r.filter fun x => rres x < 0).map (fun x => x + 1 / 2),
    ((r.filter fun x => 0 ≤ rres x).map (fun x => 1 / 2 - x)).reverse]

lemma dtPieces_sorted {r : List ℚ} (hr : r.Pairwise (· ≤ ·)) : ∀ s ∈ dtPieces r, s.Pairwise (· ≤ ·) := by
  intro s hs
  simp only [dtPieces, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [List.pairwise_map]
    exact (hr.sublist List.filter_sublist).imp fun h => by linarith
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact (hr.sublist List.filter_sublist).imp fun h => by linarith

lemma dtPieces_perm (r : List ℚ) : (dtPieces r).flatten.Perm (r.map dkey) := by
  simp only [dtPieces, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ((List.reverse_perm _).append_left _).trans ?_
  have e1 : (r.filter fun x => rres x < 0).map (fun x => x + 1 / 2) =
      (r.filter fun x => rres x < 0).map dkey :=
    List.map_congr_left fun x hx => by
      simp only [List.mem_filter, decide_eq_true_eq] at hx; simp [dkey, hx.2]
  have e2 : (r.filter fun x => 0 ≤ rres x).map (fun x => 1 / 2 - x) =
      (r.filter fun x => 0 ≤ rres x).map dkey :=
    List.map_congr_left fun x hx => by
      simp only [List.mem_filter, decide_eq_true_eq] at hx; simp [dkey, not_lt.2 hx.2]
  rw [e1, e2, ← List.map_append]
  refine List.Perm.map _ ?_
  have := List.filter_append_perm (fun x : ℚ => decide (rres x < 0)) r
  refine List.Perm.trans (List.Perm.of_eq ?_) this
  congr 1
  exact List.filter_congr fun x _ => by by_cases h : rres x < 0 <;> simp [h, not_lt.1]

lemma flatMap_dtPieces_perm (rs : List (List ℚ)) :
    (rs.flatMap dtPieces).flatten.Perm (rs.flatten.map dkey) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, List.map_append]
    exact (dtPieces_perm r).append ih

lemma length_flatMap_dtPieces (rs : List (List ℚ)) : (rs.flatMap dtPieces).length = 2 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp only [List.flatMap_cons, List.length_append, ih, dtPieces]; simp; ring

lemma sum_map_succ (f : ℚ → ℕ) : ∀ X : List ℚ, (X.map ((fun x => x + 1) ∘ f)).sum = (X.map f).sum + X.length
  | [] => rfl
  | a :: X => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_succ f X, Function.comp_apply]; ring

/-- **The `D̃` bucket merge**: runs, the two pieces of each run (`2|X|` steps), the bucket merge of the keys. -/
def dtBucketC (X : List ℚ) : Costed (List ℚ) := do
  let rs ← runsC X
  let B := (X.map fun x => lv (dkey x)).sum
  tick (2 * X.length + (rs.flatMap dtPieces).length * (B + 1))
  bucketAux (rs.flatMap dtPieces) (List.range' 0 (B + 1))

lemma dtBucketC_eq (X : List ℚ) : (dtBucketC X).val =
    (bucketAux ((runsOf X).flatMap dtPieces) (List.range' 0 ((X.map fun x => lv (dkey x)).sum + 1))).val := by
  simp only [dtBucketC, runsC, val_bind, val_tick, val_pure]

/-- **Lemma 8.1, `D̃` (value)**: a sorted permutation of `½ − |X_i − round X_i|`. -/
theorem dtBucketC_val (X : List ℚ) :
    (dtBucketC X).val.Perm (X.map fun x => 1 / 2 - |rres x|) ∧ (dtBucketC X).val.Pairwise (· ≤ ·) := by
  obtain ⟨hf, hsr, -, -⟩ := runsOf_spec X
  set B := (X.map fun x => lv (dkey x)).sum with hBdef
  have hps : ∀ s ∈ (runsOf X).flatMap dtPieces, s.Pairwise (· ≤ ·) := fun s hs => by
    obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hs
    exact dtPieces_sorted (hsr r hr) s hs
  obtain ⟨hp, hs, -⟩ := bucketAux_spec ((runsOf X).flatMap dtPieces) hps (B + 1) 0
  rw [dtBucketC_eq]
  refine ⟨hp.trans ?_, hs⟩
  have hfl := flatMap_dtPieces_perm (runsOf X)
  rw [hf] at hfl
  rw [List.filter_eq_self.2 (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hfl.subset hy)
    have : lv (dkey x) ≤ B := by
      rw [hBdef]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
    simp only [Nat.zero_le, true_and, zero_add, decide_eq_true_eq]; omega)]
  refine (hfl.map frac).trans ?_
  rw [List.map_map]
  exact List.Perm.of_eq (List.map_congr_left fun x _ => by simp [frac_dkey])

/-- **Lemma 8.1, `D̃` (operation count)**: `≤ (4 + 4R)|X| + (2R + 1)(B + 1)`, `R = 1 + #descents`. -/
theorem dtBucketC_cost (X : List ℚ) :
    (dtBucketC X).cost ≤ (4 + 4 * (1 + desc X)) * X.length +
      (2 * (1 + desc X) + 1) * ((X.map fun x => lv (dkey x)).sum + 1) := by
  obtain ⟨hf, hsr, hl, -⟩ := runsOf_spec X
  set B := (X.map fun x => lv (dkey x)).sum with hBdef
  set ps := (runsOf X).flatMap dtPieces with hps
  have hpsS : ∀ s ∈ ps, s.Pairwise (· ≤ ·) := fun s hs => by
    obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hs
    exact dtPieces_sorted (hsr r hr) s hs
  obtain ⟨hp, -, hc⟩ := bucketAux_spec ps hpsS (B + 1) 0
  have hcost : (dtBucketC X).cost = X.length + (2 * X.length + ps.length * (B + 1)) +
      (bucketAux ps (List.range' 0 (B + 1))).cost := by
    simp only [dtBucketC, runsC, cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure, hps, hBdef]; ring
  rw [hcost]
  have hfl := flatMap_dtPieces_perm (runsOf X)
  rw [hf] at hfl
  have hlen : (bucketAux ps (List.range' 0 (B + 1))).val.length ≤ X.length := by
    rw [hp.length_eq, List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [hfl.length_eq, List.length_map])
  have hsum : (ps.flatten.map fun x => if 0 ≤ lv x ∧ lv x < 0 + (B + 1) then lv x + 1 - 0 else 0).sum ≤
      B + X.length := by
    have e1 : (ps.flatten.map fun x => if 0 ≤ lv x ∧ lv x < 0 + (B + 1) then lv x + 1 - 0 else 0).sum ≤
        (ps.flatten.map fun x => lv x + 1).sum :=
      List.sum_le_sum fun x _ => by split_ifs <;> omega
    have e2 : (ps.flatten.map fun x => lv x + 1).sum = ((X.map dkey).map fun x => lv x + 1).sum :=
      (hfl.map _).sum_eq
    have e3 : ((X.map dkey).map fun x => lv x + 1).sum = B + X.length := by
      rw [List.map_map, hBdef]; exact sum_map_succ _ X
    omega
  have hpl : ps.length = 2 * (runsOf X).length := length_flatMap_dtPieces _
  have h1 : ps.length ≤ 2 * (1 + desc X) := by omega
  have h2 := Nat.mul_le_mul_left (2 * ps.length) hlen
  have h3 : 2 * ps.length * X.length ≤ 4 * (1 + desc X) * X.length := by nlinarith
  have h4 : ps.length * (B + 1) ≤ 2 * (1 + desc X) * (B + 1) := Nat.mul_le_mul_right _ h1
  nlinarith

/-- **Lemma 8.1, `D̃`, small fold**: at most four descents (five runs, Lemma 6.5) and `Σ|X_i| ≤ 16M` with
`r ≤ M` entries (Lemma 7.1) give at most `230 M + 11` steps. -/
theorem dtBucketC_cost_small {r : ℕ} (Xf : Fin r → ℚ) (M : ℕ) (hrM : r ≤ M) (hd : desc (List.ofFn Xf) ≤ 4)
    (hsmall : ∑ t, |Xf t| ≤ 16 * M) : (dtBucketC (List.ofFn Xf)).cost ≤ 230 * M + 11 := by
  have h := dtBucketC_cost (List.ofFn Xf)
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at h
  have hBQ : ((∑ t, lv (dkey (Xf t)) : ℕ) : ℚ) ≤ 16 * M + 3 / 2 * r := by
    push_cast
    calc ∑ t, (lv (dkey (Xf t)) : ℚ) ≤ ∑ t, (|Xf t| + 3 / 2) := sum_le_sum fun t _ => lv_dkey_le _
      _ = ∑ t, |Xf t| + 3 / 2 * r := by rw [sum_add_distrib]; simp; ring
      _ ≤ 16 * M + 3 / 2 * r := by linarith
  have hB : 2 * ∑ t, lv (dkey (Xf t)) ≤ 35 * M := by
    have : ((2 * ∑ t, lv (dkey (Xf t)) : ℕ) : ℚ) ≤ 35 * M := by
      push_cast at hBQ ⊢
      have : (r : ℚ) ≤ M := by exact_mod_cast hrM
      linarith
    exact_mod_cast this
  simp only [Function.comp_apply] at h
  have h4 : (4 + 4 * (1 + desc (List.ofFn Xf))) * r ≤ 24 * M := by nlinarith
  have h5 : (2 * (1 + desc (List.ofFn Xf)) + 1) * (∑ t, lv (dkey (Xf t)) + 1) ≤
      11 * (∑ t, lv (dkey (Xf t)) + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

end QuiverMutation.SimpleDesc.EvictCoord
