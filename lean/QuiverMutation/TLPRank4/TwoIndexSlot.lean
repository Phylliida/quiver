import QuiverMutation.TLPRank4.TwoIndexLine

/-!
# Two-index words in arbitrary rank, II: slots, chains and the pairwise lemma (TLP5, M1)

[P10-PROOF, "Computing the whole table for the two-index restriction"]: with central weight
`r > 0` and central formal degree `0`, the constraints of a position on the two centre heights are
the *central* constraint `0 ≤ h (t+1) - h t ≤ 1`, unary bounds on the slots `t, t + 1`, and
constants; the vertical constraints are `0 ≤ h (t+2) - h t ≤ 1`.

* `slotOf`, `lowsOf`, `upsOf`, `ConstOK`, `DiffSat`, `satAll_slot`: a list of difference
  constraints at a position, read on the slots.
* `mem_edgeCons`, `mem_endCons`; `IsLine.diffSat_edge`, `IsLine.diffSat_end`: for `r > 0` every
  constraint between the two centres follows from the central constraint (triangle windings).
* `Chain`, `ChainOn`, `dch` (`dch j i = 0` for `i ≤ j`, `⌈(i - j)/2⌉` otherwise), `chain_sound`;
  **`pairwise_feasible`**: unary bounds are simultaneously satisfiable by a chain iff every lower
  bound at `i` is at most every upper bound at `j` plus `dch j i` (the max-construction).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Chains -/

/-- The chain bound on `h i - h j`. -/
def dch (j i : ℤ) : ℤ := if i ≤ j then 0 else (i - j + 1) / 2

/-- The central and vertical constraints on all of `ℤ`. -/
def Chain (h : ℤ → ℤ) : Prop :=
  ∀ t, (0 ≤ h (t + 1) - h t ∧ h (t + 1) - h t ≤ 1) ∧ (0 ≤ h (t + 2) - h t ∧ h (t + 2) - h t ≤ 1)

/-- The central and vertical constraints inside `[α, β]`. -/
def ChainOn (α β : ℤ) (h : ℤ → ℤ) : Prop :=
  (∀ t, α ≤ t → t + 1 ≤ β → 0 ≤ h (t + 1) - h t ∧ h (t + 1) - h t ≤ 1) ∧
  (∀ t, α ≤ t → t + 2 ≤ β → 0 ≤ h (t + 2) - h t ∧ h (t + 2) - h t ≤ 1)

lemma Chain.chainOn {h : ℤ → ℤ} (hc : Chain h) (α β : ℤ) : ChainOn α β h :=
  ⟨fun t _ _ => (hc t).1, fun t _ _ => (hc t).2⟩

lemma ChainOn.growth {α β : ℤ} {h : ℤ → ℤ} (hc : ChainOn α β h) {j : ℤ} (hj : α ≤ j) :
    ∀ m : ℕ, j + m ≤ β → 0 ≤ h (j + m) - h j ∧ h (j + m) - h j ≤ ((m : ℤ) + 1) / 2
  | 0, _ => by simp
  | 1, h1 => by
    have := hc.1 j hj (by exact_mod_cast h1)
    push_cast; constructor <;> omega
  | m + 2, h2 => by
    have ih := ChainOn.growth hc hj m (by push_cast at h2; omega)
    have := hc.2 (j + m) (by omega) (by push_cast at h2; omega)
    rw [show j + (m : ℤ) + 2 = j + ((m + 2 : ℕ) : ℤ) by push_cast; ring] at this
    push_cast at ih this ⊢
    constructor <;> omega

/-- **Soundness of the chain bound.** -/
theorem chain_sound {α β : ℤ} {h : ℤ → ℤ} (hc : ChainOn α β h) {i j : ℤ} (hi : α ≤ i)
    (hi' : i ≤ β) (hj : α ≤ j) (hj' : j ≤ β) : h i - h j ≤ dch j i := by
  unfold dch
  split_ifs with hij
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    have := hc.growth hi m (by omega)
    rw [show i + (m : ℤ) = j by omega] at this
    linarith [this.1]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - j by omega)
    have := hc.growth hj m (by omega)
    rw [show j + (m : ℤ) = i by omega] at this
    rw [show i - j = (m : ℤ) by omega]
    exact this.2

lemma dch_chain (i t : ℤ) :
    (0 ≤ dch t i - dch (t + 1) i ∧ dch t i - dch (t + 1) i ≤ 1) ∧
      (0 ≤ dch t i - dch (t + 2) i ∧ dch t i - dch (t + 2) i ≤ 1) := by
  unfold dch
  split_ifs <;> omega

/-- The max-construction: the least chain above the lower bounds. -/
def lowFun (Lo : List (ℤ × ℤ)) (x0 : ℤ × ℤ) (t : ℤ) : ℤ :=
  Lo.foldr (fun x m => max m (x.2 - dch t x.1)) (x0.2 - dch t x0.1)

lemma lowFun_spec (Lo : List (ℤ × ℤ)) (x0 : ℤ × ℤ) (t : ℤ) :
    (x0.2 - dch t x0.1 ≤ lowFun Lo x0 t) ∧ (∀ x ∈ Lo, x.2 - dch t x.1 ≤ lowFun Lo x0 t) ∧
      (lowFun Lo x0 t = x0.2 - dch t x0.1 ∨ ∃ x ∈ Lo, lowFun Lo x0 t = x.2 - dch t x.1) :=
  foldr_max_spec Lo (fun x => x.2 - dch t x.1) (x0.2 - dch t x0.1)

lemma lowFun_chain (Lo : List (ℤ × ℤ)) (x0 : ℤ × ℤ) : Chain (lowFun Lo x0) := by
  intro t
  obtain ⟨a1, a2, a3⟩ := lowFun_spec Lo x0 t
  obtain ⟨b1, b2, b3⟩ := lowFun_spec Lo x0 (t + 1)
  obtain ⟨c1, c2, c3⟩ := lowFun_spec Lo x0 (t + 2)
  -- the value at `t` is attained, and every attained value is a chain
  have up : ∀ s : ℤ, ∀ d : ℤ, (∀ i, dch t i - dch s i ≤ d) →
      (lowFun Lo x0 s = x0.2 - dch s x0.1 ∨ ∃ x ∈ Lo, lowFun Lo x0 s = x.2 - dch s x.1) →
      lowFun Lo x0 s - lowFun Lo x0 t ≤ d := by
    intro s d hd hs
    rcases hs with e | ⟨x, hx, e⟩
    · rw [e]; have := hd x0.1; linarith
    · rw [e]; have := a2 x hx; have := hd x.1; linarith
  have lo : ∀ s : ℤ, (∀ i, dch s i ≤ dch t i) → lowFun Lo x0 t ≤ lowFun Lo x0 s := by
    intro s hd
    rcases a3 with e | ⟨x, hx, e⟩
    · rw [e]
      have := (lowFun_spec Lo x0 s).1; have := hd x0.1; linarith
    · rw [e]
      have := (lowFun_spec Lo x0 s).2.1 x hx; have := hd x.1; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := lo (t + 1) (fun i => by have := (dch_chain i t).1; linarith); linarith
  · exact up (t + 1) 1 (fun i => (dch_chain i t).1.2) b3
  · have := lo (t + 2) (fun i => by have := (dch_chain i t).2; linarith); linarith
  · exact up (t + 2) 1 (fun i => (dch_chain i t).2.2) c3

/-- **The pairwise lemma** [P10-PROOF, "Unary bounds are feasible together precisely when every
lower bound at `i` is at most every upper bound at `j` plus this distance"]. -/
theorem pairwise_feasible (Lo Up : List (ℤ × ℤ)) (x0 : ℤ × ℤ) (hx0 : x0 ∈ Lo)
    (hp : ∀ x ∈ Lo, ∀ y ∈ Up, x.2 ≤ y.2 + dch y.1 x.1) :
    ∃ h : ℤ → ℤ, Chain h ∧ (∀ x ∈ Lo, x.2 ≤ h x.1) ∧ (∀ y ∈ Up, h y.1 ≤ y.2) := by
  refine ⟨lowFun Lo x0, lowFun_chain Lo x0, fun x hx => ?_, fun y hy => ?_⟩
  · have := (lowFun_spec Lo x0 x.1).2.1 x hx
    have e : dch x.1 x.1 = 0 := by unfold dch; simp
    linarith
  · rcases (lowFun_spec Lo x0 y.1).2.2 with e | ⟨x, hx, e⟩
    · rw [e]; have := hp x0 hx0 y hy; linarith
    · rw [e]; have := hp x hx y hy; linarith

/-! ### Constraint lists read on the slots -/

section Slots

variable (c : ℤ → Fin n)

/-- `v` is one of the two centres of position `t`. -/
def IsCen (t : ℤ) (v : Fin n) : Prop := v = c t ∨ v = c (t + 1)

instance (t : ℤ) (v : Fin n) : Decidable (IsCen c t v) := by unfold IsCen; infer_instance

/-- The slot of a centre at position `t`. -/
def slotOf (t : ℤ) (v : Fin n) : ℤ := if v = c t then t else t + 1

/-- Lower bounds on slots: constraints `p_u - p_v ≤ x` with `u` exterior and `v` a centre. -/
def lowsOf (t : ℤ) (C : List (Fin n × Fin n × ℤ)) : List (ℤ × ℤ) :=
  (C.filter fun x => ¬ IsCen c t x.1 ∧ IsCen c t x.2.1).map fun x => (slotOf c t x.2.1, -x.2.2)

/-- Upper bounds on slots: constraints `p_v - p_u ≤ x` with `v` a centre and `u` exterior. -/
def upsOf (t : ℤ) (C : List (Fin n × Fin n × ℤ)) : List (ℤ × ℤ) :=
  (C.filter fun x => IsCen c t x.1 ∧ ¬ IsCen c t x.2.1).map fun x => (slotOf c t x.1, x.2.2)

/-- The constraints between exterior vertices (heights `0`). -/
def ConstOK (t : ℤ) (C : List (Fin n × Fin n × ℤ)) : Prop :=
  ∀ x ∈ C, ¬ IsCen c t x.1 → ¬ IsCen c t x.2.1 → 0 ≤ x.2.2

/-- The constraints between the two centres. -/
def DiffSat (t : ℤ) (C : List (Fin n × Fin n × ℤ)) (h : ℤ → ℤ) : Prop :=
  ∀ x ∈ C, IsCen c t x.1 → IsCen c t x.2.1 → h (slotOf c t x.1) - h (slotOf c t x.2.1) ≤ x.2.2

lemma mem_lowsOf {t : ℤ} {C : List (Fin n × Fin n × ℤ)} {y : ℤ × ℤ} :
    y ∈ lowsOf c t C ↔ ∃ x ∈ C, ¬ IsCen c t x.1 ∧ IsCen c t x.2.1 ∧ y = (slotOf c t x.2.1, -x.2.2) := by
  unfold lowsOf
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨x, hx, h1, h2, rfl⟩
  · rintro ⟨x, hx, h1, h2, rfl⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩

lemma mem_upsOf {t : ℤ} {C : List (Fin n × Fin n × ℤ)} {y : ℤ × ℤ} :
    y ∈ upsOf c t C ↔ ∃ x ∈ C, IsCen c t x.1 ∧ ¬ IsCen c t x.2.1 ∧ y = (slotOf c t x.1, x.2.2) := by
  unfold upsOf
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨x, hx, h1, h2, rfl⟩
  · rintro ⟨x, hx, h1, h2, rfl⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩

lemma cenH_slot (t : ℤ) (h : ℤ → ℤ) (v : Fin n) :
    cenH c t (h t) (h (t + 1)) v = if IsCen c t v then h (slotOf c t v) else 0 := by
  unfold cenH IsCen slotOf
  by_cases h1 : v = c t
  · simp [h1]
  · by_cases h2 : v = c (t + 1)
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **A constraint list on the slots.** -/
theorem satAll_slot (t : ℤ) (C : List (Fin n × Fin n × ℤ)) (h : ℤ → ℤ) :
    SatAll C (cenH c t (h t) (h (t + 1))) ↔
      (∀ y ∈ lowsOf c t C, y.2 ≤ h y.1) ∧ (∀ y ∈ upsOf c t C, h y.1 ≤ y.2) ∧ ConstOK c t C ∧
        DiffSat c t C h := by
  unfold SatAll
  simp only [cenH_slot]
  constructor
  · intro hS
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx h1 h2 => ?_, fun x hx h1 h2 => ?_⟩
    · obtain ⟨x, hx, h1, h2, rfl⟩ := (mem_lowsOf c).1 hy
      have := hS x hx; rw [if_neg h1, if_pos h2] at this; simp only; linarith
    · obtain ⟨x, hx, h1, h2, rfl⟩ := (mem_upsOf c).1 hy
      have := hS x hx; rw [if_pos h1, if_neg h2] at this; simp only; linarith
    · have := hS x hx; rw [if_neg h1, if_neg h2] at this; linarith
    · have := hS x hx; rw [if_pos h1, if_pos h2] at this; exact this
  · rintro ⟨hL, hU, hK, hD⟩ x hx
    by_cases h1 : IsCen c t x.1 <;> by_cases h2 : IsCen c t x.2.1
    · rw [if_pos h1, if_pos h2]; exact hD x hx h1 h2
    · rw [if_pos h1, if_neg h2]
      have := hU _ ((mem_upsOf c).2 ⟨x, hx, h1, h2, rfl⟩); simp only at this; linarith
    · rw [if_neg h1, if_pos h2]
      have := hL _ ((mem_lowsOf c).2 ⟨x, hx, h1, h2, rfl⟩); simp only at this; linarith
    · rw [if_neg h1, if_neg h2]; have := hK x hx h1 h2; linarith

lemma slotOf_fst (t : ℤ) : slotOf c t (c t) = t := by simp [slotOf]

end Slots

/-! ### Membership in the edge and end constraint lists -/

lemma mem_edgeCons {B : Mat n} {g : Fin n → Fin n → ℤ} {x : Fin n × Fin n × ℤ} :
    x ∈ edgeCons B g ↔ ∃ i j, 0 < B i j ∧ (x = (i, j, g i j) ∨ x = (j, i, 1 - g i j)) := by
  unfold edgeCons
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    split_ifs at h with hij
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      exact ⟨i, j, hij, h⟩
    · simp at h
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, ?_⟩
    rw [if_pos hij]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact h

lemma mem_endCons {B : Mat n} {g : Fin n → Fin n → ℤ} {x : Fin n × Fin n × ℤ} :
    x ∈ endCons B g ↔ ∃ i k j, 0 < B i k ∧ 0 < B k j ∧ x = (j, i, 1 - g i k - g k j) := by
  unfold endCons
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, k, j, h⟩
    split_ifs at h with hij
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      exact ⟨i, k, j, hij.1, hij.2, h⟩
    · simp at h
  · rintro ⟨i, k, j, h1, h2, h⟩
    refine ⟨i, k, j, ?_⟩
    rw [if_pos ⟨h1, h2⟩]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact h

/-! ### The constraints between the two centres follow from the central constraint (`r > 0`) -/

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma slotOf_snd (t : ℤ) : slotOf c t (c (t + 1)) = t + 1 := by
  simp [slotOf, L.ne t]

/-- Two distinct centres of position `t` are `c t, c (t+1)` in some order. -/
lemma cen_pair {t : ℤ} {i j : Fin n} (hi : IsCen c t i) (hj : IsCen c t j) (hij : i ≠ j) :
    (i = c t ∧ j = c (t + 1)) ∨ (i = c (t + 1) ∧ j = c t) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hij

variable {t : ℤ} (hr : 0 < Bt t (c t) (c (t + 1))) (hG0 : Gt t (c t) (c (t + 1)) = 0)
  {h : ℤ → ℤ} (hch : 0 ≤ h (t + 1) - h t ∧ h (t + 1) - h t ≤ 1)
include hr hG0 hch

/-- **The edge constraints between the centres are the central constraint.** -/
lemma diffSat_edge : DiffSat c t (edgeCons (Bt t) (Gt t)) h := by
  intro x hx h1 h2
  obtain ⟨i, j, hij, hx⟩ := mem_edgeCons.1 hx
  have hsk := L.skew t
  have hne : i ≠ j := ne_of_pos hsk hij
  rcases hx with rfl | rfl
  · rcases L.cen_pair h1 h2 hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [slotOf_fst, L.slotOf_snd, hG0]; linarith [hch.1]
    · exfalso; have := hsk (c t) (c (t + 1)); linarith
  · rcases L.cen_pair h1 h2 hne.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; have := hsk (c t) (c (t + 1)); linarith
    · simp only [slotOf_fst, L.slotOf_snd, hG0]; linarith [hch.2]

/-- **The two-path constraints between the centres follow from the central constraint**
(windings of the triangles through the central arrow). -/
lemma diffSat_end : DiffSat c t (endCons (Bt t) (Gt t)) h := by
  intro x hx h1 h2
  obtain ⟨i, k, j, hik, hkj, rfl⟩ := mem_endCons.1 hx
  have hsk := L.skew t
  have hji : j ≠ i := fun e => by rw [e] at hkj; have := hsk i k; linarith
  have hr' : 0 < Bt t (c t) (c (t + 1)) := hr
  rcases L.cen_pair h1 h2 hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `c (t+1) → k → c t`: directed triangle
    have := (L.ref t).tri_fwd hsk hik hkj hr'
    simp only [slotOf_fst, L.slotOf_snd]
    rw [hG0] at this; linarith [hch.1]
  · -- `c t → k → c (t+1)`: transitive triangle
    have := (L.ref t).tri_trans hsk hik hkj hr'
    simp only [slotOf_fst, L.slotOf_snd]
    rw [hG0] at this; linarith [hch.2]

end IsLine

end QuiverMutation.TLP
