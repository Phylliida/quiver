import QuiverMutation.SimpleDesc.EvictCoordCost

/-!
# LEVICT coordinate sorts, part 7: the bucket merge (`LEVICT-PROOF.md` Lemma 8.1, `Ã` case)

Input: the list `X` of scaled coordinates (`X = λ/L`), a bound `B ≥ |⌊X_i⌋|`. Within one nondecreasing run of `X`
the entries with a common integer part `β` are contiguous with nondecreasing fractional parts. The procedure
`bucketC`: cut `X` into runs; for each level `b = 0, 1, …, B` merge the stretches with `⌊x⌋ = ±b` of all runs
(at most `2R` sorted pieces, `R` = number of runs) into the group `G_b`, and merge the groups into the running
result in order of decreasing level (`bucketAux`).

* `bucketC_val`: the result is the list of fractional parts sorted increasingly;
* `bucketC_cost` (**Lemma 8.1**): at most `(2 + 2R)|X| + R(B + 1) + Σ_i (|⌊X_i⌋| + 1)` steps — an element of
  level `b` takes part in `b + 1` result merges.
For a small fold (`Σ|X_i| ≤ 16m`, Lemma 7.1) and at most five runs (Lemma 6.5) this is `O(m)` (`bucketC_cost_small`).
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset QuiverMutation.Costed

set_option linter.unusedSectionVars false

/-- Fractional part. -/
def frac (x : ℚ) : ℚ := x - ⌊x⌋

/-- The level `|⌊x⌋|`. -/
def lv (x : ℚ) : ℕ := (⌊x⌋).natAbs

/-- The stretches of level `b` of one run (fractional parts). -/
def piecesAt (b : ℕ) (r : List ℚ) : List (List ℚ) :=
  ((r.filter fun x => ⌊x⌋ = (b : ℤ)).map frac) ::
    (if b = 0 then [] else [(r.filter fun x => ⌊x⌋ = -(b : ℤ)).map frac])

/-- Merge the groups of the levels `bs` (the first level is merged last). -/
def bucketAux (rs : List (List ℚ)) : List ℕ → Costed (List ℚ)
  | [] => pure []
  | b :: bs => do
    let g ← mergeAllC (rs.flatMap (piecesAt b))
    let rest ← bucketAux rs bs
    mergeC g rest

/-- **The bucket merge.** Cutting the runs into stretches scans each run once and visits each of the `B + 1`
levels once per run. -/
def bucketC (X : List ℚ) (B : ℕ) : Costed (List ℚ) := do
  let rs ← runsC X
  tick (X.length + rs.length * (B + 1))
  bucketAux rs (List.range' 0 (B + 1))

/-! ### Pieces -/

lemma length_filter_eq_sum (p : ℚ → Bool) : ∀ F : List ℚ,
    (F.filter p).length = (F.map fun x => if p x then 1 else 0).sum
  | [] => rfl
  | a :: F => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs <;> simp [length_filter_eq_sum p F] <;> omega

lemma piecesAt_perm (b : ℕ) (r : List ℚ) :
    (piecesAt b r).flatten.Perm ((r.filter fun x => lv x = b).map frac) := by
  induction r with
  | nil => simp only [piecesAt]; split_ifs <;> simp
  | cons a r ih =>
    simp only [piecesAt] at ih ⊢
    by_cases hb : b = 0
    · subst hb
      simp only [if_true, List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
      have : (⌊a⌋ = ((0 : ℕ) : ℤ)) ↔ lv a = 0 := by simp [lv]
      by_cases ha : lv a = 0
      · rw [List.filter_cons_of_pos (by simpa using this.2 ha), List.filter_cons_of_pos (by simpa using ha)]
        simpa using ih
      · rw [List.filter_cons_of_neg (by simpa using fun h => ha (this.1 h)),
          List.filter_cons_of_neg (by simpa using ha)]
        exact ih
    · simp only [if_neg hb, List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
      have hlv : lv a = b ↔ ⌊a⌋ = (b : ℤ) ∨ ⌊a⌋ = -(b : ℤ) := by simp only [lv]; omega
      by_cases h1 : ⌊a⌋ = (b : ℤ)
      · rw [List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_neg (by simp; omega),
          List.filter_cons_of_pos (by simpa using hlv.2 (Or.inl h1))]
        simpa using ih
      · by_cases h2 : ⌊a⌋ = -(b : ℤ)
        · rw [List.filter_cons_of_neg (by simpa using h1), List.filter_cons_of_pos (by simpa using h2),
            List.filter_cons_of_pos (by simpa using hlv.2 (Or.inr h2))]
          simp only [List.map_cons]
          exact (List.perm_middle).trans (List.Perm.cons _ ih)
        · rw [List.filter_cons_of_neg (by simpa using h1), List.filter_cons_of_neg (by simpa using h2),
            List.filter_cons_of_neg (by simpa using fun h => (hlv.1 h).elim h1 h2)]
          exact ih

lemma piecesAt_sorted (b : ℕ) {r : List ℚ} (hr : r.Pairwise (· ≤ ·)) :
    ∀ s ∈ piecesAt b r, s.Pairwise (· ≤ ·) := by
  have key : ∀ β : ℤ, ((r.filter fun x => ⌊x⌋ = β).map frac).Pairwise (· ≤ ·) := by
    intro β
    rw [List.pairwise_map]
    refine (hr.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy hxy => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    simp only [frac, hx.2, hy.2]; linarith
  intro s hs
  simp only [piecesAt, List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact key _
  · split_ifs at hs
    · simp at hs
    · simp only [List.mem_singleton] at hs; subst hs; exact key _

lemma pieces_flatten_perm (b : ℕ) (rs : List (List ℚ)) :
    (rs.flatMap (piecesAt b)).flatten.Perm ((rs.flatten.filter fun x => lv x = b).map frac) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, List.filter_append, List.map_append]
    exact (piecesAt_perm b r).append ih

lemma length_flatMap_piecesAt (c : ℕ) : ∀ rs : List (List ℚ), (rs.flatMap (piecesAt c)).length ≤ 2 * rs.length
  | [] => by simp
  | r :: rs => by
    have h1 : (piecesAt c r).length ≤ 2 := by simp only [piecesAt]; split_ifs <;> simp
    have := length_flatMap_piecesAt c rs
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-! ### Value and cost of `bucketAux` -/

lemma bucketAux_spec (rs : List (List ℚ)) (hrs : ∀ r ∈ rs, r.Pairwise (· ≤ ·)) : ∀ (n c : ℕ),
    (bucketAux rs (List.range' c n)).val.Perm
        ((rs.flatten.filter fun x => c ≤ lv x ∧ lv x < c + n).map frac) ∧
      (bucketAux rs (List.range' c n)).val.Pairwise (· ≤ ·) ∧
      (bucketAux rs (List.range' c n)).cost ≤
        2 * rs.length * (bucketAux rs (List.range' c n)).val.length +
          (rs.flatten.map fun x => if c ≤ lv x ∧ lv x < c + n then lv x + 1 - c else 0).sum
  | 0, c => by simp [bucketAux]
  | n + 1, c => by
    obtain ⟨hp, hs, hc⟩ := bucketAux_spec rs hrs n (c + 1)
    set F := rs.flatten
    set g := (mergeAllC (rs.flatMap (piecesAt c))).val with hg
    set rest := (bucketAux rs (List.range' (c + 1) n)).val with hrest
    have hgp : g.Perm ((F.filter fun x => lv x = c).map frac) :=
      (mergeAllC_perm _).trans (pieces_flatten_perm c rs)
    have hgs : g.Pairwise (· ≤ ·) := mergeAllC_sorted _ fun s hs => by
      obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hs
      exact piecesAt_sorted c (hrs r hr) s hs
    have hgc : (mergeAllC (rs.flatMap (piecesAt c))).cost ≤ 2 * rs.length * g.length := by
      have h1 := mergeAllC_cost (rs.flatMap (piecesAt c))
      have h2 := length_flatMap_piecesAt c rs
      rw [hg, mergeAllC_length]
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hval : (bucketAux rs (List.range' c (n + 1))).val = List.merge g rest fun a b => decide (a ≤ b) := by
      simp only [List.range'_succ, bucketAux, mergeC, val_bind, val_tick, val_pure]; rfl
    have hcost : (bucketAux rs (List.range' c (n + 1))).cost =
        (mergeAllC (rs.flatMap (piecesAt c))).cost + ((bucketAux rs (List.range' (c + 1) n)).cost +
          (g.length + rest.length)) := by
      simp only [List.range'_succ, bucketAux, mergeC, cost_bind, cost_tick, cost_pure, val_bind]; rfl
    -- the filter identity
    have hsplit : ((F.filter fun x => c ≤ lv x ∧ lv x < c + (n + 1)).map frac).Perm
        ((F.filter fun x => lv x = c).map frac ++ (F.filter fun x => c + 1 ≤ lv x ∧ lv x < c + 1 + n).map frac) := by
      rw [← List.map_append]
      refine List.Perm.map _ ?_
      have := List.filter_append_perm (fun x => decide (lv x = c))
        (F.filter fun x => c ≤ lv x ∧ lv x < c + (n + 1))
      refine this.symm.trans ?_
      rw [List.filter_filter, List.filter_filter]
      refine List.Perm.append (List.Perm.of_eq (List.filter_congr fun x _ => ?_))
        (List.Perm.of_eq (List.filter_congr fun x _ => ?_))
      · rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hval]
      exact (List.merge_perm_append _).trans ((hgp.append hp).trans hsplit.symm)
    · rw [hval]; exact List.Pairwise.merge (r := (· ≤ ·)) hgs hs
    · rw [hcost, hval, (List.merge_perm_append _).length_eq, List.length_append]
      have hgl : g.length = (F.map fun x => if lv x = c then 1 else 0).sum := by
        rw [hgp.length_eq, List.length_map, length_filter_eq_sum]; simp
      have hrl : rest.length = (F.map fun x => if c + 1 ≤ lv x ∧ lv x < c + 1 + n then 1 else 0).sum := by
        rw [hp.length_eq, List.length_map, length_filter_eq_sum]; simp
      have hpt : (F.map fun x => if c ≤ lv x ∧ lv x < c + (n + 1) then lv x + 1 - c else 0).sum =
          (F.map fun x => if lv x = c then 1 else 0).sum +
            (F.map fun x => if c + 1 ≤ lv x ∧ lv x < c + 1 + n then 1 else 0).sum +
            (F.map fun x => if c + 1 ≤ lv x ∧ lv x < c + 1 + n then lv x + 1 - (c + 1) else 0).sum := by
        rw [← List.sum_map_add, ← List.sum_map_add]
        congr 1; refine List.map_congr_left fun x _ => ?_
        split_ifs <;> omega
      rw [hpt, ← hgl, ← hrl]
      nlinarith

/-! ### The bucket merge -/

/-- **Lemma 8.1 (value).** The bucket merge returns the fractional parts sorted increasingly. -/
theorem bucketC_val {r : ℕ} (Xf : Fin r → ℚ) (B : ℕ) (hB : ∀ t, lv (Xf t) ≤ B) :
    (bucketC (List.ofFn Xf) B).val = List.ofFn ((fun t => frac (Xf t)) ∘ Tuple.sort (fun t => frac (Xf t))) := by
  obtain ⟨hf, hsr, -, -⟩ := runsOf_spec (List.ofFn Xf)
  obtain ⟨hp, hs, -⟩ := bucketAux_spec (runsOf (List.ofFn Xf)) hsr (B + 1) 0
  have hval : (bucketC (List.ofFn Xf) B).val = (bucketAux (runsOf (List.ofFn Xf)) (List.range' 0 (B + 1))).val := by
    simp only [bucketC, runsC, val_bind, val_tick, val_pure]
  rw [hval]
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hs ?_ ?_
  · rw [List.pairwise_ofFn]; intro i j hij; exact Tuple.monotone_sort _ hij.le
  · refine hp.trans ?_
    rw [hf, List.filter_eq_self.2 (fun x hx => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
      simpa using Nat.lt_succ_of_le (hB t))]
    rw [List.map_ofFn]
    exact ((Tuple.sort _).ofFn_comp_perm _).symm

/-- **Lemma 8.1 (operation count).** With `R` the number of runs of `X`:
`cost ≤ (2 + 2R)|X| + R(B + 1) + Σ_i (|⌊X_i⌋| + 1)`. -/
theorem bucketC_cost (X : List ℚ) (B : ℕ) (hB : ∀ x ∈ X, lv x ≤ B) :
    (bucketC X B).cost ≤ (2 + 2 * (runsOf X).length) * X.length + (runsOf X).length * (B + 1) +
      (X.map fun x => lv x + 1).sum := by
  obtain ⟨hf, hsr, -, -⟩ := runsOf_spec X
  obtain ⟨hp, -, hc⟩ := bucketAux_spec (runsOf X) hsr (B + 1) 0
  have hcost : (bucketC X B).cost = X.length + (X.length + (runsOf X).length * (B + 1)) +
      (bucketAux (runsOf X) (List.range' 0 (B + 1))).cost := by
    simp only [bucketC, runsC, cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure]; ring
  rw [hcost]
  rw [hf] at hp hc
  have hlen : (bucketAux (runsOf X) (List.range' 0 (B + 1))).val.length ≤ X.length := by
    rw [hp.length_eq, List.length_map]; exact List.length_filter_le _ _
  have hsum : (X.map fun x => if 0 ≤ lv x ∧ lv x < 0 + (B + 1) then lv x + 1 - 0 else 0).sum =
      (X.map fun x => lv x + 1).sum := by
    congr 1; refine List.map_congr_left fun x hx => ?_
    rw [if_pos ⟨Nat.zero_le _, by have := hB x hx; omega⟩]; rfl
  rw [hsum] at hc
  have := Nat.mul_le_mul_left (2 * (runsOf X).length) hlen
  nlinarith


/-- **Lemma 8.1 for a small fold**: with at most five runs (Lemma 6.5) and `Σ_i |X_i| ≤ 16 r` (Lemma 7.1, `r ≤ m`),
using the bound `B = Σ_i |⌊X_i⌋|`, the bucket merge takes at most `115 r + 5` steps. -/
theorem bucketC_cost_small {r : ℕ} (Xf : Fin r → ℚ) (hR : (runsOf (List.ofFn Xf)).length ≤ 5)
    (hsmall : ∑ t, |Xf t| ≤ 16 * r) :
    (bucketC (List.ofFn Xf) (∑ t, lv (Xf t))).cost ≤ 115 * r + 5 := by
  have hlv : ∀ t, (lv (Xf t) : ℚ) ≤ |Xf t| + 1 := by
    intro t
    have e : (lv (Xf t) : ℚ) = |((⌊Xf t⌋ : ℤ) : ℚ)| := by simp [lv, Nat.cast_natAbs]
    rw [e]
    exact abs_le.2 ⟨by linarith [neg_abs_le (Xf t), Int.lt_floor_add_one (Xf t)],
      by linarith [le_abs_self (Xf t), Int.floor_le (Xf t)]⟩
  have hsumQ : ((∑ t, lv (Xf t) : ℕ) : ℚ) ≤ 17 * r := by
    push_cast
    calc ∑ t, (lv (Xf t) : ℚ) ≤ ∑ t, (|Xf t| + 1) := sum_le_sum fun t _ => hlv t
      _ = ∑ t, |Xf t| + r := by rw [sum_add_distrib]; simp
      _ ≤ 17 * r := by linarith
  have hsum : ∑ t, lv (Xf t) ≤ 17 * r := by exact_mod_cast hsumQ
  have hB : ∀ x ∈ List.ofFn Xf, lv x ≤ ∑ t, lv (Xf t) := fun x hx => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    exact single_le_sum (f := fun t => lv (Xf t)) (fun _ _ => Nat.zero_le _) (mem_univ t)
  have h := bucketC_cost (List.ofFn Xf) _ hB
  have hl : (List.map (fun x => lv x + 1) (List.ofFn Xf)).sum = ∑ t, lv (Xf t) + r := by
    rw [List.map_ofFn, List.sum_ofFn]; simp only [Function.comp_apply]; rw [sum_add_distrib]; simp
  rw [hl, List.length_ofFn] at h
  nlinarith


/-! ### The rotation: sorted fractional parts ↦ sorted residuals (`Ã`) -/

/-- Subtract `1` from the `s` largest entries of a sorted list and move them to the front (`m` steps). -/
def rot (F : List ℚ) (N s : ℕ) : List ℚ := (F.drop (N - s)).map (· - 1) ++ F.take (N - s)

lemma rot_eq {N : ℕ} (f : Fin N → ℚ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t < 1) (s : ℕ) :
    let τ := Tuple.sort f
    let ρ : Fin N → ℚ := fun t => f t - if N - s ≤ (τ.symm t : ℕ) then 1 else 0
    rot (List.ofFn (f ∘ τ)) N s = List.ofFn (ρ ∘ Tuple.sort ρ) := by
  intro τ ρ
  show rot (List.ofFn (f ∘ τ)) N s = List.ofFn (ρ ∘ Tuple.sort ρ)
  have hmono : Monotone (f ∘ τ) := Tuple.monotone_sort f
  set F := List.ofFn (f ∘ τ) with hF
  have hFs : F.Pairwise (· ≤ ·) := by rw [hF, List.pairwise_ofFn]; intro i j hij; exact hmono hij.le
  have hFmem : ∀ x ∈ F, 0 ≤ x ∧ x < 1 := fun x hx => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx; exact ⟨hf0 _, hf1 _⟩
  refine List.Perm.eq_of_pairwise' (r := fun x y : ℚ => x ≤ y) ?_ ?_ ?_
  · -- `rot` is sorted
    rw [rot, List.pairwise_append]
    refine ⟨?_, hFs.sublist (List.take_sublist _ _), fun x hx y hy => ?_⟩
    · rw [List.pairwise_map]
      exact (hFs.sublist (List.drop_sublist _ _)).imp fun h => by linarith
    · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
      have := (hFmem x' (List.mem_of_mem_drop hx')).2
      have := (hFmem y (List.mem_of_mem_take hy)).1
      linarith
  · rw [List.pairwise_ofFn]; intro i j hij; exact Tuple.monotone_sort ρ hij.le
  · -- `rot` is a permutation of the residuals
    have hρτ : List.ofFn (ρ ∘ τ) = F.take (N - s) ++ (F.drop (N - s)).map (· - 1) := by
      apply List.ext_getElem
      · simp [hF]
      · intro i h1 h2
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        simp only [Function.comp_apply, ρ, Equiv.symm_apply_apply]
        by_cases hi : i < N - s
        · rw [List.getElem_append_left (by simp [hF]; omega)]
          simp only [hF, List.getElem_take, List.getElem_ofFn, Function.comp_apply]
          rw [if_neg (by simp; omega)]; ring
        · rw [List.getElem_append_right (by simp [hF]; omega)]
          simp only [hF, List.getElem_map, List.getElem_drop, List.getElem_ofFn, Function.comp_apply,
            List.length_take, List.length_ofFn]
          rw [if_pos (by simp; omega)]
          have e : N - s + (i - min (N - s) N) = i := by omega
          simp only [e]
    rw [rot]
    refine (List.perm_append_comm.trans ?_)
    rw [← hρτ]
    exact ((τ.ofFn_comp_perm ρ).trans ((Tuple.sort ρ).ofFn_comp_perm ρ).symm)

/-- **Lemma 8.1, `Ã` (value).** The bucket merge followed by the rotation computes the sorted residual list of
the `Ã` procedure: `atSort n L l = L • λ'/L` with `λ'/L` listed as `rot (bucketC X B) (n + 1) s`. -/
theorem atSort_bucket (n : ℕ) {L : ℚ} (hL : L ≠ 0) (l : Fin (n + 1) → ℚ) (B : ℕ)
    (hB : ∀ t, lv (l t / L) ≤ B) :
    List.ofFn (fun t => atSort n L l t / L) =
      rot (bucketC (List.ofFn fun t => l t / L) B).val (n + 1) (-∑ t, ⌊l t / L⌋).toNat := by
  rw [bucketC_val _ B hB]
  set s0 := (-∑ u, ⌊l u / L⌋).toNat
  set τ := Tuple.sort (fun u => l u / L - (⌊l u / L⌋ : ℚ)) with hτ
  set ρa : Fin (n + 1) → ℚ := fun t => l t / L -
    ((⌊l t / L⌋ + if n + 1 - s0 ≤ (τ.symm t : ℕ) then 1 else 0 : ℤ) : ℚ) with hρa
  set ρb : Fin (n + 1) → ℚ := fun t => (l t / L - (⌊l t / L⌋ : ℚ)) -
    if n + 1 - s0 ≤ (τ.symm t : ℕ) then 1 else 0 with hρb
  have e1 : ∀ t, atSort n L l t = L * (ρa ∘ Tuple.sort ρa) t := fun t => rfl
  have e : (fun t => atSort n L l t / L) = ρa ∘ Tuple.sort ρa := by
    funext t; rw [e1]; field_simp
  have hρ : ρa = ρb := by funext t; simp only [hρa, hρb]; push_cast; split_ifs <;> ring
  have h := rot_eq (fun t => frac (l t / L)) (fun t => by simp only [frac]; linarith [Int.floor_le (l t / L)])
    (fun t => by simp only [frac]; linarith [Int.lt_floor_add_one (l t / L)]) s0
  simp only [frac] at h ⊢
  rw [h, e, hρ]
  rfl

end QuiverMutation.SimpleDesc.EvictCoord
