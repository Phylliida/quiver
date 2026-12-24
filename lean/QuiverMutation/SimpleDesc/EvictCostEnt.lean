import QuiverMutation.SimpleDesc.EvictCostPrune
import QuiverMutation.SimpleDesc.EvictTrace

/-!
# LEVICT costs: exhaustion and the choice of the entrant (steps 1–2)

With the call data, a pairing costs `2 len j + 3` (`pval`).
* `posC`: the block snapshot (all positive labels of `S`), `Σ_j (2 len j + 5) ≤ n(2n + 5)`, once per block.
* `servC`: the least unserved positive snapshot label. By Lemma 3.3 (`CI.snapI`, or the definition of a new
  snapshot) the first unserved snapshot label of `S` is positive, so one evaluation suffices: `5n + 3`.
* `fillC`: the least positive label of `S` with the fewest resident neighbours, by scanning `d = 0, 1, …` (`scanD`):
  `n(5r + 6)` if the entrant has `r` resident neighbours; a scan finding nothing (exhaustion) costs `n(5n + 6)`.
`entC_spec`: `none` exactly when the call is exhausted, otherwise LEVICT's entrant `entOf c s`, together with the
snapshot and served set of the step (`snapOf`, `srvOf`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- The block snapshot: evaluate every label. -/
def posC (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) : List (Fin n) → Costed (Finset (Fin n))
  | [] => pure ∅
  | j :: js => do
    tick (2 * D.len j + 5)
    let P ← posC c A D js
    pure (if c.inS j ∧ 0 < pval c A D j then insert j P else P)

/-- The service scan. -/
def servC (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (snap srv : Finset (Fin n)) :
    List (Fin n) → Costed (Option (Fin n))
  | [] => pure none
  | j :: js => do
    tick 3
    if j ∈ snap ∧ j ∉ srv ∧ c.inS j then do
      tick (2 * D.len j + 3)
      if 0 < pval c A D j then pure (some j) else servC c A D snap srv js
    else servC c A D snap srv js

/-- Scan for a positive label of `S` with exactly `d` resident neighbours. -/
def scanD (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (d : ℕ) : List (Fin n) → Costed (Option (Fin n))
  | [] => pure none
  | j :: js => do
    tick 3
    if c.inS j ∧ D.len j + (if j ∈ A then 1 else 0) = d then do
      tick (2 * D.len j + 3)
      if 0 < pval c A D j then pure (some j) else scanD c A D d js
    else scanD c A D d js

/-- The fill scan over `d = d₀, d₀ + 1, …` (fuel `f`). -/
def fillC (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) : ℕ → ℕ → Costed (Option (Fin n))
  | 0, _ => pure none
  | f + 1, d => do
    let r ← scanD c A D d (List.finRange n)
    match r with
    | some j => pure (some j)
    | none => fillC c A D f (d + 1)

/-- The snapshot of the step: a new one at a block start. -/
def snapC (c : Ctx n) (s : St n) (D : Dat n) : Costed (Finset (Fin n)) :=
  if s.k % n = 0 then posC c s.A D (List.finRange n) else pure s.snap

/-- **Steps 1–2, costed**: the entrant (`none` = exhausted), the snapshot and the served set of the step. -/
def entC (c : Ctx n) (s : St n) (D : Dat n) : Costed (Option (Fin n) × Finset (Fin n) × Finset (Fin n)) := do
  let snap ← snapC c s D
  let srv := if s.k % n = 0 then ∅ else s.srv
  let r ← servC c s.A D snap srv (List.finRange n)
  match r with
  | some j => pure (some j, snap, srv)
  | none => do
    let f ← fillC c s.A D (n + 1) 0
    pure (f, snap, srv)

/-! ### Values -/

section Val

variable {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (hD : DI c W A D)
include hD

lemma posC_val : ∀ js : List (Fin n), (posC c A D js).val = js.toFinset.filter fun j => c.inS j ∧ 0 < c.p W j
  | [] => by simp [posC]
  | j :: js => by
    simp only [posC, val_bind, val_tick, val_pure, posC_val js, pval_eq hD, List.toFinset_cons]
    ext l; by_cases h : c.inS j ∧ 0 < c.p W j
    · rw [if_pos h]; by_cases hl : l = j
      · subst hl; simp [h]
      · simp [hl]
    · rw [if_neg h]; by_cases hl : l = j
      · subst hl; simp only [mem_filter, mem_insert, true_or, true_and]; exact ⟨fun h' => absurd h'.2 h, fun h' => absurd h' h⟩
      · simp [hl]

lemma servC_val (snap srv : Finset (Fin n)) : ∀ js : List (Fin n), (servC c A D snap srv js).val =
    js.find? (fun j => decide (j ∈ snap) && decide (j ∉ srv) && decide (c.inS j) && decide (0 < c.p W j))
  | [] => rfl
  | j :: js => by
    simp only [servC, val_bind, val_tick, List.find?_cons, pval_eq hD]
    by_cases h : j ∈ snap ∧ j ∉ srv ∧ c.inS j
    · rw [if_pos h]; simp only [val_bind, val_tick]
      by_cases hp : 0 < c.p W j
      · simp [h, hp]
      · simp [h, hp, servC_val snap srv js]
    · rw [if_neg h, servC_val snap srv js]
      have : (decide (j ∈ snap) && decide (j ∉ srv) && decide (c.inS j) && decide (0 < c.p W j)) = false := by
        simp only [not_and] at h; by_cases h1 : j ∈ snap <;> by_cases h2 : j ∈ srv <;> simp_all
      rw [this]

lemma nbr_eq (hc : CtxOK c) (j : Fin n) : c.nbr A j = D.len j + (if j ∈ A then 1 else 0) := by
  rw [len_eq_card hD.pk j, Ctx.nbr]
  by_cases hj : j ∈ A
  · rw [if_pos hj]
    have e : A.filter (fun m => c.G j m ≠ 0) = insert j (A.filter fun i => i ≠ j ∧ c.G j i ≠ 0) := by
      ext m; by_cases hm : m = j
      · subst hm; simp [hj, hc.diag m]
      · simp [hm]
    rw [e, card_insert_of_notMem (by simp)]
  · rw [if_neg hj, add_zero]
    congr 1; ext m; by_cases hm : m = j
    · subst hm; simp [hj]
    · simp [hm]

lemma scanD_val (hc : CtxOK c) (d : ℕ) : ∀ js : List (Fin n), (scanD c A D d js).val =
    js.find? (fun j => decide (c.inS j) && decide (c.nbr A j = d) && decide (0 < c.p W j))
  | [] => rfl
  | j :: js => by
    simp only [scanD, val_bind, val_tick, List.find?_cons, pval_eq hD, ← nbr_eq hD hc]
    by_cases h : c.inS j ∧ c.nbr A j = d
    · rw [if_pos h]; simp only [val_bind, val_tick]
      by_cases hp : 0 < c.p W j
      · simp [h, hp]
      · simp [h, hp, scanD_val hc d js]
    · rw [if_neg h, scanD_val hc d js]
      have : (decide (c.inS j) && decide (c.nbr A j = d) && decide (0 < c.p W j)) = false := by
        simp only [not_and] at h; by_cases h1 : c.inS j <;> simp_all
      rw [this]

end Val

lemma idxOf_le_of_find {α : Type} [DecidableEq α] {p : α → Bool} :
    ∀ (l : List α) {m a : α}, l.find? p = some m → a ∈ l → p a = true → l.idxOf m ≤ l.idxOf a
  | [], _, _, h, _, _ => by simp at h
  | b :: l, m, a, h, ha, hpa => by
    rw [List.find?_cons] at h
    by_cases hb : p b = true
    · rw [hb] at h; simp only [Option.some.injEq] at h; subst h; simp
    · simp only [Bool.not_eq_true] at hb
      rw [hb] at h
      have hmb : m ≠ b := fun e => by
        have := List.find?_some h; rw [e, hb] at this; exact absurd this (by simp)
      have hab : a ≠ b := fun e => by rw [e, hb] at hpa; exact absurd hpa (by simp)
      rw [List.idxOf_cons_ne _ (Ne.symm hmb), List.idxOf_cons_ne _ (Ne.symm hab)]
      have := idxOf_le_of_find l h ((List.mem_cons.1 ha).resolve_left hab) hpa
      omega

lemma argmin_of_find {α : Type} [DecidableEq α] {f : α → ℕ} {l : List α} {d : ℕ} {m : α}
    (hmin : ∀ a ∈ l, d ≤ f a) (h : l.find? (fun a => decide (f a = d)) = some m) : l.argmin f = some m := by
  have hm := List.mem_of_find?_eq_some h
  have hfm : f m = d := by simpa using List.find?_some h
  rw [List.argmin_eq_some_iff]
  refine ⟨hm, fun a ha => hfm ▸ hmin a ha, fun a ha hle => ?_⟩
  exact idxOf_le_of_find l h ha (by have := hmin a ha; simp; omega)

section Fill

variable {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (hD : DI c W A D) (hc : CtxOK c)
include hD hc

lemma fillC_val : ∀ (f d : ℕ), (∀ j, c.inS j → 0 < c.p W j → d ≤ c.nbr A j) → (∀ j, c.nbr A j < d + f) →
    (fillC c A D f d).val = (toL (posSet c W)).argmin (c.nbr A)
  | 0, d, h1, h2 => by
    have : toL (posSet c W) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]; intro j hj
      simp only [mem_toL, posSet, mem_filter, mem_univ, true_and] at hj
      have := h1 j hj.1 hj.2; have := h2 j; omega
    rw [this]; rfl
  | f + 1, d, h1, h2 => by
    simp only [fillC, val_bind, scanD_val hD hc]
    have hfe : (List.finRange n).find? (fun j => decide (c.inS j) && decide (c.nbr A j = d) &&
        decide (0 < c.p W j)) = (toL (posSet c W)).find? (fun j => decide (c.nbr A j = d)) := by
      rw [toL, find?_filter_eq']
      refine find?_congr' _ fun j _ => ?_
      simp only [posSet, mem_filter, mem_univ, true_and]
      by_cases h1 : c.inS j <;> by_cases h2 : 0 < c.p W j <;> by_cases h3 : c.nbr A j = d <;> simp [h1, h2, h3]
    rw [hfe]
    rcases hr : (toL (posSet c W)).find? (fun j => decide (c.nbr A j = d)) with _ | j
    · refine fillC_val f (d + 1) (fun j hj hp => ?_) (fun j => by have := h2 j; omega)
      have hd := h1 j hj hp
      rcases Nat.lt_or_eq_of_le hd with h | h
      · omega
      · exfalso
        have hjl : j ∈ toL (posSet c W) := mem_toL.2 (by simp [posSet, hj, hp])
        have := List.find?_eq_none.1 hr j hjl
        simp [← h] at this
    · simp only [val_pure]
      refine (argmin_of_find (fun a ha => ?_) hr).symm
      simp only [mem_toL, posSet, mem_filter, mem_univ, true_and] at ha
      exact h1 a ha.1 ha.2

end Fill

/-- **Steps 1–2, value**. -/
theorem entC_spec {c : Ctx n} (hc : CtxOK c) {s : St n} {D : Dat n} (hD : DI c s.W s.A D) :
    (entC c s D).val.2 = (snapOf c s, srvOf s) ∧
      ((entC c s D).val.1 = none ↔ ∀ j, c.inS j → c.p s.W j ≤ 0) ∧
      ∀ x, (entC c s D).val.1 = some x → x = entOf c s := by
  have hsnap : (snapC c s D).val = snapOf c s := by
    unfold snapOf snapC; split_ifs
    · rw [posC_val hD]; ext j; simp [posSet]
    · rfl
  have hfill := fillC_val hD hc (n + 1) 0 (fun _ _ _ => Nat.zero_le _) (fun j => by
    have : c.nbr s.A j ≤ n := (card_le_univ _).trans (by simp)
    omega)
  simp only [entC, val_bind]
  rw [hsnap, servC_val hD]
  have hent : entOf c s = match (List.finRange n).find? (fun j => decide (j ∈ snapOf c s) &&
      decide (j ∉ srvOf s) && decide (c.inS j) && decide (0 < c.p s.W j)) with
      | some j => j
      | none => ((toL (posSet c s.W)).argmin (c.nbr s.A)).getD c.y := rfl
  have hsrv : (if s.k % n = 0 then ∅ else s.srv) = srvOf s := rfl
  rw [hsrv]
  rcases hr : (List.finRange n).find? (fun j => decide (j ∈ snapOf c s) && decide (j ∉ srvOf s) &&
      decide (c.inS j) && decide (0 < c.p s.W j)) with _ | j
  · simp only [val_bind, val_pure]
    rw [hfill]
    refine ⟨by first | trivial | rfl, ⟨fun h j hj => ?_, fun h => ?_⟩, fun x hx => ?_⟩
    · by_contra hp; push Not at hp
      have : toL (posSet c s.W) ≠ [] := fun h' => by
        have : j ∈ toL (posSet c s.W) := mem_toL.2 (by simp [posSet, hj, hp])
        rw [h'] at this; simp at this
      exact this (List.argmin_eq_none.1 h)
    · rw [List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]; intro j hj
      simp only [mem_toL, posSet, mem_filter, mem_univ, true_and] at hj
      have := h j hj.1; omega
    · rw [hent, hr]; simp only; rw [hx]; rfl
  · simp only [val_pure]
    have hj := List.find?_some hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨⟨_, _⟩, hjS⟩, hjp⟩ := hj
    refine ⟨by first | trivial | rfl, ⟨fun h => by simp at h, fun h => absurd (h j hjS) (by omega)⟩,
      fun x hx => ?_⟩
    simp only [Option.some.injEq] at hx
    rw [hent, hr, hx]

/-! ### Costs -/

/-- Resident-neighbour count from the arrays. -/
def nbrD (A : Finset (Fin n)) (D : Dat n) (j : Fin n) : ℕ := D.len j + (if j ∈ A then 1 else 0)

/-- `Σ_j [d ≤ nbr j ≤ r] (2 nbr j + 3)`. -/
def Tsum (A : Finset (Fin n)) (D : Dat n) (d r : ℕ) : ℕ :=
  ∑ j : Fin n, if d ≤ nbrD A D j ∧ nbrD A D j ≤ r then 2 * nbrD A D j + 3 else 0

lemma len_le_n {c : Ctx n} {A : Finset (Fin n)} {D : Dat n} (h : PK c A D) (j : Fin n) : D.len j ≤ n := by
  rw [len_eq_card h j]; exact (card_le_univ _).trans (by simp)

lemma posC_cost (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (hl : ∀ j, D.len j ≤ n) :
    ∀ js : List (Fin n), (posC c A D js).cost ≤ js.length * (2 * n + 5)
  | [] => by simp [posC]
  | j :: js => by
    simp only [posC, cost_bind, cost_tick, cost_pure, List.length_cons]
    have := posC_cost c A D hl js; have := hl j; nlinarith

lemma servC_cost {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (hD : DI c W A D)
    (snap srv : Finset (Fin n)) (hpos : ∀ j ∈ snap, j ∉ srv → c.inS j → 0 < c.p W j) :
    ∀ js : List (Fin n), (servC c A D snap srv js).cost ≤ 3 * js.length + 2 * n + 3
  | [] => by simp [servC]
  | j :: js => by
    have hl := len_le_n hD.pk j
    have ih := servC_cost hD snap srv hpos js
    by_cases h : j ∈ snap ∧ j ∉ srv ∧ c.inS j
    · have hp : 0 < pval c A D j := by rw [pval_eq hD]; exact hpos j h.1 h.2.1 h.2.2
      simp only [servC, if_pos h, if_pos hp, cost_bind, cost_tick, cost_pure, val_bind, val_tick,
        List.length_cons]; omega
    · simp only [servC, if_neg h, cost_bind, cost_tick, val_bind, val_tick, List.length_cons]; omega

lemma scanD_cost (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (d : ℕ) :
    ∀ js : List (Fin n), js.Nodup → (scanD c A D d js).cost ≤
      3 * js.length + ∑ j ∈ js.toFinset, (if nbrD A D j = d then 2 * nbrD A D j + 3 else 0)
  | [] => by simp [scanD]
  | j :: js => by
    intro hnd
    have hnd' := List.nodup_cons.1 hnd
    have ih := scanD_cost c A D d js hnd'.2
    rw [List.toFinset_cons, sum_insert (by simpa using hnd'.1)]
    have hle : D.len j ≤ nbrD A D j := by unfold nbrD; omega
    by_cases h : c.inS j ∧ D.len j + (if j ∈ A then 1 else 0) = d
    · have e : nbrD A D j = d := h.2
      rw [if_pos e]
      by_cases hp : 0 < pval c A D j
      · simp only [scanD, if_pos h, if_pos hp, cost_bind, cost_tick, cost_pure, val_bind, val_tick,
          List.length_cons]; omega
      · simp only [scanD, if_pos h, if_neg hp, cost_bind, cost_tick, val_bind, val_tick, List.length_cons]
        omega
    · simp only [scanD, if_neg h, cost_bind, cost_tick, val_bind, val_tick, List.length_cons]
      have : 0 ≤ (if nbrD A D j = d then 2 * nbrD A D j + 3 else 0) := Nat.zero_le _
      omega

lemma scanD_found (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (d : ℕ) :
    ∀ (js : List (Fin n)) (x : Fin n), (scanD c A D d js).val = some x → nbrD A D x = d
  | [], _, h => by simp [scanD] at h
  | j :: js, x, h => by
    by_cases h1 : c.inS j ∧ D.len j + (if j ∈ A then 1 else 0) = d
    · by_cases hp : 0 < pval c A D j
      · simp only [scanD, if_pos h1, if_pos hp, val_bind, val_tick, val_pure, Option.some.injEq] at h
        subst h; exact h1.2
      · simp only [scanD, if_pos h1, if_neg hp, val_bind, val_tick] at h; exact scanD_found c A D d js x h
    · simp only [scanD, if_neg h1, val_bind, val_tick] at h; exact scanD_found c A D d js x h

lemma fillC_found (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) :
    ∀ (f d : ℕ) (x : Fin n), (fillC c A D f d).val = some x → d ≤ nbrD A D x
  | 0, _, _, h => by simp [fillC] at h
  | f + 1, d, x, h => by
    simp only [fillC, val_bind] at h
    rcases hr : (scanD c A D d (List.finRange n)).val with _ | j <;> rw [hr] at h
    · have := fillC_found c A D f (d + 1) x h; omega
    · simp only [val_pure, Option.some.injEq] at h; subst h
      rw [scanD_found c A D d _ _ hr]

lemma Tsum_split (A : Finset (Fin n)) (D : Dat n) {d r : ℕ} (h : d ≤ r) :
    (∑ j : Fin n, if nbrD A D j = d then 2 * nbrD A D j + 3 else 0) + Tsum A D (d + 1) r = Tsum A D d r := by
  unfold Tsum; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : nbrD A D j = d
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
  · rw [if_neg h1, zero_add]
    by_cases h2 : d + 1 ≤ nbrD A D j ∧ nbrD A D j ≤ r
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

lemma Tsum_le (A : Finset (Fin n)) (D : Dat n) (d r : ℕ) : Tsum A D d r ≤ n * (2 * r + 3) := by
  unfold Tsum
  calc (∑ j : Fin n, if d ≤ nbrD A D j ∧ nbrD A D j ≤ r then 2 * nbrD A D j + 3 else 0)
      ≤ ∑ _j : Fin n, (2 * r + 3) := Finset.sum_le_sum fun j _ => by split_ifs with h <;> omega
    _ = n * (2 * r + 3) := by simp

lemma fillC_cost (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) : ∀ (f d : ℕ),
    (∀ x, (fillC c A D f d).val = some x →
      (fillC c A D f d).cost + 3 * n * d ≤ 3 * n * (nbrD A D x + 1) + Tsum A D d (nbrD A D x)) ∧
    ((fillC c A D f d).val = none → (fillC c A D f d).cost + 3 * n * d ≤ 3 * n * (d + f) + Tsum A D d (d + f))
  | 0, d => by simp [fillC]
  | f + 1, d => by
    have hs := scanD_cost c A D d (List.finRange n) (List.nodup_finRange n)
    simp only [List.length_finRange, List.toFinset_finRange] at hs
    obtain ⟨ih1, ih2⟩ := fillC_cost c A D f (d + 1)
    have hm : 3 * n * (d + 1) = 3 * n * d + 3 * n := by ring
    simp only [fillC, val_bind, cost_bind]
    rcases hr : (scanD c A D d (List.finRange n)).val with _ | j
    · dsimp only
      refine ⟨fun x hx => ?_, fun hx => ?_⟩
      · have hge := fillC_found c A D f (d + 1) x hx
        have := ih1 x hx
        have hsp := Tsum_split A D (show d ≤ nbrD A D x by omega)
        omega
      · have := ih2 hx
        have hsp := Tsum_split A D (show d ≤ d + 1 + f by omega)
        rw [show d + (f + 1) = d + 1 + f by ring]
        omega
    · simp only [val_pure, cost_pure, add_zero]
      refine ⟨fun x hx => ?_, fun hx => by simp at hx⟩
      simp only [Option.some.injEq] at hx; subst hx
      have he := scanD_found c A D d _ _ hr
      rw [he]
      have : Tsum A D d d = ∑ j : Fin n, if nbrD A D j = d then 2 * nbrD A D j + 3 else 0 := by
        unfold Tsum; exact Finset.sum_congr rfl fun j _ => by
          by_cases h : nbrD A D j = d
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
      rw [this]; omega

/-- **Steps 1–2, cost**: a block start `n(2n + 5)`, the service scan `5n + 3`, the fill scan `n(5r + 6)` (entrant with
`r` resident neighbours) or `n(5n + 8)` (exhaustion). -/
theorem entC_cost {c : Ctx n} (hc : CtxOK c) {s : St n} {D : Dat n} (hD : DI c s.W s.A D)
    (hsnapI : ∀ j ∈ s.snap, j ∉ s.srv → c.inS j → 0 < c.p s.W j) :
    (entC c s D).cost ≤ (if s.k % n = 0 then n * (2 * n + 5) else 0) + (5 * n + 3) +
      (match (entC c s D).val.1 with
        | none => n * (5 * n + 8)
        | some x => n * (5 * c.nbr s.A x + 6)) := by
  have hl := len_le_n hD.pk
  have hsnap : (snapC c s D).cost ≤ if s.k % n = 0 then n * (2 * n + 5) else 0 := by
    unfold snapC; split_ifs
    · have := posC_cost c s.A D hl (List.finRange n); simpa using this
    · simp
  have hpos : ∀ j ∈ (snapC c s D).val, j ∉ (if s.k % n = 0 then ∅ else s.srv) → c.inS j → 0 < c.p s.W j := by
    unfold snapC; split_ifs with hk
    · intro j hj _ _; rw [posC_val hD] at hj; simp at hj; exact hj.2
    · intro j hj hjs hjS; exact hsnapI j hj hjs hjS
  have hsv := servC_cost hD _ _ hpos (List.finRange n)
  simp only [List.length_finRange] at hsv
  have hnbr : ∀ x, nbrD s.A D x = c.nbr s.A x := fun x => (nbr_eq hD hc x).symm
  obtain ⟨hf1, hf2⟩ := fillC_cost c s.A D (n + 1) 0
  simp only [entC, cost_bind, val_bind]
  rcases hr : (servC c s.A D (snapC c s D).val (if s.k % n = 0 then ∅ else s.srv) (List.finRange n)).val with
    _ | j
  · simp only [cost_bind, val_bind, cost_pure, val_pure, add_zero]
    rcases hfr : (fillC c s.A D (n + 1) 0).val with _ | x <;> dsimp only
    · have h1 := hf2 hfr
      have h2 := Tsum_le s.A D 0 (0 + (n + 1))
      simp only [mul_zero, add_zero, zero_add] at h1 h2 ⊢
      nlinarith
    · have h1 := hf1 x hfr
      have h2 := Tsum_le s.A D 0 (nbrD s.A D x)
      rw [hnbr] at h1 h2
      simp only [mul_zero, add_zero] at h1 ⊢
      nlinarith
  · simp only [cost_pure, val_pure, add_zero]
    have : 0 ≤ n * (5 * c.nbr s.A j + 6) := Nat.zero_le _
    omega

end QuiverMutation.SimpleDesc.Evict
