import QuiverMutation.AnyClass

/-!
# Winding numbers and wiggle classes ([FN, Thm 2.14])

Chordless cycles, winding numbers of linear orders [FN, Def 2.10], [Ne, (wind formula)], and
`Λ(B)`: the orders in which every chordless cycle has winding number `1` if it is forward
oriented, `-1` if backward oriented, `0` otherwise.

**Theorem `fn_wiggle`** ([FN, Thm 2.14], formerly an axiom): two linear orders with equal winding
numbers on all chordless cycles are related by rotations and exchanges of adjacent unjoined
vertices. Proof:
* the winding number is the sum of a cochain `η_o` (`eta`) around the cycle; if the cochains of
  `o` and `o'` have equal sums around all chordless cycles, they have equal sums along all closed
  walks (`closed_walk_zero`: split at repeated vertices and at chords), so `η_{o'} - η_o` is the
  coboundary of a potential `g` (`exists_potential`, by integrating along paths from a root of each
  component);
* rotating the first vertex `x` adds the coboundary of the indicator of `x` (`eta_rotO`); a vertex of
  maximal potential that comes first in `o` among those precedes all its neighbours, so it can be
  moved to the front by exchanges (`exists_front`) and rotated, which lowers `Σ g` (`moves_of_pot`);
* when `g` is constant the two orders induce the same orientation, and bubble sort finishes
  (`swaps_of_sameOr`, induction on the number of inversions).

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.
[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A chordless cycle `w 0 - w 1 - ⋯ - w (ℓ-1) - w 0` (length `ℓ ≥ 3`) of the underlying graph. -/
structure IsChordlessCycle (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop where
  three : 3 ≤ ℓ
  inj : Function.Injective w
  adj : ∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0
  chordless : ∀ i j, i ≠ j → j ≠ finRotate ℓ i → i ≠ finRotate ℓ j → B (w i) (w j) = 0

/-- Forward oriented: all arrows `w i → w (i+1)`. -/
def IsFwd (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop := ∀ i, 0 < B (w i) (w (finRotate ℓ i))

/-- Backward oriented: all arrows `w (i+1) → w i`. -/
def IsBwd (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop := ∀ i, B (w i) (w (finRotate ℓ i)) < 0

instance (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Decidable (IsFwd B w) := by
  unfold IsFwd; infer_instance

instance (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Decidable (IsBwd B w) := by
  unfold IsBwd; infer_instance

/-- The position of a vertex in the linear order `o` (position `a` holds vertex `o a`). -/
def opos (o : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := (o.symm v).val

/-- The winding number of a cycle in a linear order [Ne, (eq:wind formula)]. -/
def wind (B : Mat n) (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  ∑ i, ((if 0 < B (w i) (w (finRotate ℓ i)) ∧ opos o (w (finRotate ℓ i)) < opos o (w i) then 1 else 0) -
    (if B (w i) (w (finRotate ℓ i)) < 0 ∧ opos o (w i) < opos o (w (finRotate ℓ i)) then 1 else 0))

/-- `o ∈ Λ(B)`. -/
def InLambda (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
    wind B o w = if IsFwd B w then 1 else if IsBwd B w then -1 else 0


/-- The summand of `wind`: the wrap cochain of a linear order on joined pairs. -/
def eta (B : Mat n) (o : Equiv.Perm (Fin n)) (v w : Fin n) : ℤ :=
  (if 0 < B v w ∧ opos o w < opos o v then 1 else 0) -
    (if B v w < 0 ∧ opos o v < opos o w then 1 else 0)

lemma wind_eq_sum_eta (B : Mat n) (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    wind B o w = ∑ i, eta B o (w i) (w (finRotate ℓ i)) := rfl

lemma eta_anti {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) (v w : Fin n) :
    eta B o w v = -eta B o v w := by
  unfold eta; rw [hB v w]; simp only [neg_pos, neg_lt_zero]; split_ifs <;> omega

lemma eta_zero {B : Mat n} {o : Equiv.Perm (Fin n)} {v w : Fin n} (h : B v w = 0) :
    eta B o v w = 0 := by
  unfold eta; simp [h]

lemma opos_injective (o : Equiv.Perm (Fin n)) {v w : Fin n} (h : opos o v = opos o w) : v = w :=
  o.symm.injective (Fin.ext h)

lemma ne_of_joined {B : Mat n} (hB : IsSkew B) {v w : Fin n} (h : B v w ≠ 0) : v ≠ w := by
  rintro rfl; have := hB v v; omega

/-- Two orders induce the same orientation on every joined pair. -/
def SameOr (B : Mat n) (o o' : Equiv.Perm (Fin n)) : Prop :=
  ∀ v w, B v w ≠ 0 → (opos o v < opos o w ↔ opos o' v < opos o' w)

lemma eta_congr_of_sameOr {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : SameOr B o o') (v w : Fin n) : eta B o v w = eta B o' v w := by
  by_cases hvw : B v w = 0
  · rw [eta_zero hvw, eta_zero hvw]
  have hwv : B w v ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hvw
  unfold eta
  simp only [h v w hvw, h w v hwv]

lemma sameOr_of_eta {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : ∀ v w, B v w ≠ 0 → eta B o v w = eta B o' v w) : SameOr B o o' := by
  intro v w hvw
  have hne := ne_of_joined hB hvw
  have h1 : opos o v ≠ opos o w := fun e => hne (opos_injective o e)
  have h2 : opos o' v ≠ opos o' w := fun e => hne (opos_injective o' e)
  have := h v w hvw
  unfold eta at this
  constructor <;> intro hlt <;> split_ifs at this <;> omega

/-! ### Rotations -/

/-- Moving the first vertex of the order to the end. -/
def rotO {m : ℕ} (o : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 1)) :=
  (finRotate (m + 1)).trans o

lemma opos_rotO {m : ℕ} (o : Equiv.Perm (Fin (m + 1))) (v : Fin (m + 1)) :
    opos (rotO o) v = if o.symm v = 0 then m else opos o v - 1 := by
  unfold opos rotO
  rw [Equiv.symm_trans_apply]
  set q := o.symm v
  split_ifs with hq
  · rw [hq, show (finRotate (m + 1)).symm 0 = Fin.last m by
      rw [Equiv.symm_apply_eq, finRotate_last]]
    simp
  · set p := (finRotate (m + 1)).symm q with hp
    have hpq : finRotate (m + 1) p = q := by rw [hp, Equiv.apply_symm_apply]
    have hpl : p ≠ Fin.last m := by
      rintro h; rw [h, finRotate_last] at hpq; exact hq hpq.symm
    have := coe_finRotate_of_ne_last hpl
    rw [hpq] at this; omega

lemma opos_lt (o : Equiv.Perm (Fin n)) (v : Fin n) : opos o v < n := (o.symm v).isLt

/-- Rotating the first vertex `x` adds the coboundary of the indicator of `x`. -/
lemma eta_rotO {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) (o : Equiv.Perm (Fin (m + 1)))
    {v w : Fin (m + 1)} (hvw : B v w ≠ 0) :
    eta B (rotO o) v w = eta B o v w +
      ((if v = o 0 then 1 else 0) - (if w = o 0 then 1 else 0)) := by
  have hne := ne_of_joined hB hvw
  have hpos : ∀ u, (u = o 0 ↔ opos o u = 0) := by
    intro u; unfold opos; constructor
    · rintro rfl; simp
    · intro h; rw [← o.apply_symm_apply u]; congr 1; exact Fin.ext h
  have hr : ∀ u, opos (rotO o) u = if opos o u = 0 then m else opos o u - 1 := by
    intro u; rw [opos_rotO]; congr 1; simp only [opos, Fin.ext_iff, Fin.val_zero]
  have hv := opos_lt o v; have hw := opos_lt o w
  have h1 : opos o v ≠ opos o w := fun e => hne (opos_injective o e)
  unfold eta
  rw [hr v, hr w]
  simp only [hpos v, hpos w]
  split_ifs <;> omega

/-! ### Exchanges -/

/-- Exchanging positions `a` and `b`. -/
def swapO (o : Equiv.Perm (Fin n)) (a b : Fin n) : Equiv.Perm (Fin n) := (Equiv.swap a b).trans o

lemma opos_swapO (o : Equiv.Perm (Fin n)) (a b v : Fin n) :
    opos (swapO o a b) v = (Equiv.swap a b (o.symm v)).val := by
  simp [opos, swapO, Equiv.symm_trans_apply, Equiv.symm_swap]

/-- One exchange of adjacent unjoined vertices. -/
def SwapStep (B : Mat n) (o o2 : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, b.val = a.val + 1 ∧ B (o a) (o b) = 0 ∧ o2 = swapO o a b

/-- The number of pairs ordered differently by `o` and `o'`. -/
def invCount (o o' : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    opos o p.1 < opos o p.2 ∧ opos o' p.2 < opos o' p.1).card

lemma eq_of_invCount_zero {o o' : Equiv.Perm (Fin n)} (h : invCount o o' = 0) : o = o' := by
  have hmono : ∀ v w, opos o v < opos o w → opos o' v < opos o' w := by
    intro v w hlt
    by_contra hge
    have hne : v ≠ w := by rintro rfl; exact lt_irrefl _ hlt
    have h2 : opos o' w < opos o' v := by
      have h3 : opos o' v ≠ opos o' w := fun e => hne (opos_injective o' e)
      omega
    have : (v, w) ∈ Finset.univ.filter fun p : Fin n × Fin n =>
        opos o p.1 < opos o p.2 ∧ opos o' p.2 < opos o' p.1 := by simp [hlt, h2]
    unfold invCount at h
    rw [Finset.card_eq_zero] at h; rw [h] at this; simp at this
  -- `q ↦ o'⁻¹ (o q)` is strictly monotone, hence the identity
  have hsm : StrictMono fun q : Fin n => o'.symm (o q) := by
    intro q q' hqq'
    have := hmono (o q) (o q') (by simp [opos]; exact hqq')
    simpa [opos] using this
  have hid : ∀ q, o'.symm (o q) = q := by
    intro q
    have h1 : q ≤ o'.symm (o q) := hsm.le_apply
    have h2 : o'.symm (o q) ≤ q := hsm.dual.le_apply (x := OrderDual.toDual q)
    exact le_antisymm h2 h1
  ext q; have := hid q; rw [Equiv.symm_apply_eq] at this; rw [this]

lemma exists_adjacent_inv {o o' : Equiv.Perm (Fin n)} (h : invCount o o' ≠ 0) :
    ∃ a b : Fin n, b.val = a.val + 1 ∧ opos o' (o b) < opos o' (o a) := by
  by_contra hno
  push Not at hno
  have hadj : ∀ a b : Fin n, b.val = a.val + 1 → opos o' (o a) < opos o' (o b) := by
    intro a b hab
    have hle := hno a b hab
    have hne : opos o' (o a) ≠ opos o' (o b) := by
      intro e; have := o.injective (opos_injective o' e); rw [this] at hab; omega
    omega
  have hlt : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 → opos o' (o a) < opos o' (o b) := by
    intro d
    induction d with
    | zero => intro a b hab; exact hadj a b (by omega)
    | succ d ih =>
      intro a b hab
      have hc : a.val + d + 1 < n := by have := b.isLt; omega
      exact lt_trans (ih a ⟨a.val + d + 1, hc⟩ rfl) (hadj _ b (by simp; omega))
  apply h
  unfold invCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨v, w⟩ - ⟨h1, h2⟩
  dsimp only at h1 h2
  have := hlt (opos o w - opos o v - 1) (o.symm v) (o.symm w) (by simp only [opos] at h1 ⊢; omega)
  simp only [Equiv.apply_symm_apply] at this
  omega

lemma swap_step_props {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : SameOr B o o')
    {a b : Fin n} (hab : b.val = a.val + 1) (hinv : opos o' (o b) < opos o' (o a)) :
    B (o a) (o b) = 0 ∧ SameOr B (swapO o a b) o' ∧ invCount (swapO o a b) o' < invCount o o' := by
  have hoa : opos o (o a) = a.val := by simp [opos]
  have hob : opos o (o b) = b.val := by simp [opos]
  have h0 : B (o a) (o b) = 0 := by
    by_contra hj
    have := (h _ _ hj).1 (by omega)
    omega
  have h0' : B (o b) (o a) = 0 := by rw [hB, h0, neg_zero]
  have hpair : ∀ v w, B v w ≠ 0 → ¬ (o.symm v = a ∧ o.symm w = b) := by
    rintro v w hvw ⟨h1, h2⟩; apply hvw
    rw [← o.apply_symm_apply v, ← o.apply_symm_apply w, h1, h2]; exact h0
  have hpair' : ∀ v w, B v w ≠ 0 → ¬ (o.symm v = b ∧ o.symm w = a) := by
    rintro v w hvw ⟨h1, h2⟩; apply hvw
    rw [← o.apply_symm_apply v, ← o.apply_symm_apply w, h1, h2]; exact h0'
  refine ⟨h0, ?_, ?_⟩
  · intro v w hvw
    rw [opos_swapO, opos_swapO, ← Fin.lt_def, swap_lt_iff hab (hpair v w hvw) (hpair' v w hvw),
      Fin.lt_def]
    exact h v w hvw
  · unfold invCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(o a, o b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, opos_swapO,
          Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, not_and]
        intro h1; omega
    · rintro ⟨v, w⟩ hvw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvw ⊢
      obtain ⟨h1, h2⟩ := hvw
      refine ⟨?_, h2⟩
      rw [opos_swapO, opos_swapO] at h1
      by_cases e1 : o.symm v = a ∧ o.symm w = b
      · rw [e1.1, e1.2, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1; omega
      by_cases e2 : o.symm v = b ∧ o.symm w = a
      · exfalso
        have hv : v = o b := by rw [← e2.1, Equiv.apply_symm_apply]
        have hw : w = o a := by rw [← e2.2, Equiv.apply_symm_apply]
        rw [hv, hw] at h2; omega
      rw [← Fin.lt_def, swap_lt_iff hab e1 e2] at h1
      exact h1

/-- **Bubble sort**: orders with the same orientation on joined pairs are related by exchanges of
adjacent unjoined vertices. -/
theorem swaps_of_sameOr {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : SameOr B o o') : Relation.ReflTransGen (SwapStep B) o o' := by
  induction hN : invCount o o' using Nat.strong_induction_on generalizing o with
  | _ N ih =>
    by_cases h0 : invCount o o' = 0
    · rw [eq_of_invCount_zero h0]
    obtain ⟨a, b, hab, hinv⟩ := exists_adjacent_inv h0
    obtain ⟨hz, hsame, hlt⟩ := swap_step_props hB h hab hinv
    exact Relation.ReflTransGen.head ⟨a, b, hab, hz, rfl⟩ (ih _ (hN ▸ hlt) hsame rfl)

/-- A vertex preceding all its neighbours can be moved to the front by such exchanges. -/
lemma exists_front {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) (o : Equiv.Perm (Fin (m + 1)))
    {x : Fin (m + 1)} (hx : ∀ u, B x u ≠ 0 → opos o x < opos o u) :
    ∃ o1 : Equiv.Perm (Fin (m + 1)), o1 0 = x ∧ SameOr B o o1 := by
  set p := o.symm x
  refine ⟨(Fin.cycleRange p).symm.trans o, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [show (Fin.cycleRange p).symm 0 = p by rw [Equiv.symm_apply_eq, Fin.cycleRange_self]]
    simp [p]
  · have hval : ∀ q : Fin (m + 1), (Fin.cycleRange p q).val =
        if q.val < p.val then q.val + 1 else if q.val = p.val then 0 else q.val := by
      intro q
      rcases lt_trichotomy q p with h | h | h
      · rw [Fin.coe_cycleRange_of_lt h, if_pos (show (q : ℕ) < p from h)]
      · subst h; simp [Fin.cycleRange_self]
      · rw [Fin.cycleRange_of_gt h, if_neg (by omega), if_neg (by omega)]
    have hop : ∀ v, opos ((Fin.cycleRange p).symm.trans o) v =
        (Fin.cycleRange p (o.symm v)).val := by
      intro v; simp [opos, Equiv.symm_trans_apply]
    intro v w hvw
    rw [hop, hop, hval, hval]
    have hne := ne_of_joined hB hvw
    have h1 : opos o v ≠ opos o w := fun e => hne (opos_injective o e)
    simp only [opos] at h1
    by_cases hv : v = x
    · subst hv
      have := hx w hvw
      simp only [opos, p] at this ⊢
      split_ifs <;> omega
    by_cases hw : w = x
    · subst hw
      have := hx v (by rw [hB]; exact neg_ne_zero.2 hvw)
      simp only [opos, p] at this ⊢
      split_ifs <;> omega
    have hv' : (o.symm v).val ≠ p.val := fun e => hv (by
      rw [← o.apply_symm_apply v, Fin.ext e]; simp [p])
    have hw' : (o.symm w).val ≠ p.val := fun e => hw (by
      rw [← o.apply_symm_apply w, Fin.ext e]; simp [p])
    simp only [opos]
    split_ifs <;> omega

/-- One move of a linear order: a rotation or an exchange of adjacent unjoined vertices. -/
def OMove {m : ℕ} (B : Mat (m + 1)) (o o2 : Equiv.Perm (Fin (m + 1))) : Prop :=
  o2 = rotO o ∨ SwapStep B o o2

lemma sum_pot_step {m : ℕ} (g : Fin (m + 1) → ℕ) {x : Fin (m + 1)} (hx : 1 ≤ g x) :
    ∑ v, (if v = x then g v - 1 else g v) = (∑ v, g v) - 1 := by
  have h1 := Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ x) g
  have h2 := Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ x)
    (fun v => if v = x then g v - 1 else g v)
  have h3 : ∑ v ∈ Finset.univ \ {x}, (if v = x then g v - 1 else g v) =
      ∑ v ∈ Finset.univ \ {x}, g v :=
    Finset.sum_congr rfl fun v hv => if_neg (by simpa using hv)
  rw [h3, if_pos rfl] at h2
  omega

/-- One reduction step: for a nonconstant potential, a vertex `x` of maximal potential that comes
first in `o` among those precedes all its neighbours; it is brought to the front by exchanges and
rotated, which lowers `g x` by one. -/
lemma pot_step {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {o o' : Equiv.Perm (Fin (m + 1))}
    {g : Fin (m + 1) → ℕ} (hg : ∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = (g v : ℤ) - g w)
    (hconst : ¬ ∀ v w, g v = g w) :
    ∃ (x : Fin (m + 1)) (o1 : Equiv.Perm (Fin (m + 1))), 1 ≤ g x ∧ o1 0 = x ∧ SameOr B o o1 ∧
      ∀ v w, B v w ≠ 0 → eta B o' v w - eta B (rotO o1) v w =
        ((if v = x then g v - 1 else g v : ℕ) : ℤ) - ((if w = x then g w - 1 else g w : ℕ) : ℤ) := by
  push Not at hconst
  obtain ⟨v1, w1, hvw1⟩ := hconst
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ g ⟨v1, Finset.mem_univ _⟩
  set M := g y
  have hSne : (Finset.univ.filter fun v => g v = M).Nonempty := ⟨y, by simp [M]⟩
  obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image _ (opos o) hSne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxmin
  have hM : 1 ≤ M := by
    have := hy v1 (Finset.mem_univ _); have := hy w1 (Finset.mem_univ _); omega
  -- `x` precedes all its neighbours in `o`
  have hsrc : ∀ u, B x u ≠ 0 → opos o x < opos o u := by
    intro u hxu
    have hne := ne_of_joined hB hxu
    have h1 : opos o x ≠ opos o u := fun e => hne (opos_injective o e)
    by_cases hu : g u = M
    · have := hxmin u hu; omega
    · have hlt : g u < M := lt_of_le_of_ne (hy u (Finset.mem_univ _)) hu
      have := hg x u hxu
      rw [hxS] at this
      unfold eta at this
      split_ifs at this <;> omega
  obtain ⟨o1, ho1, hs1⟩ := exists_front hB o hsrc
  have hg'v : ∀ v, (((if v = x then g v - 1 else g v : ℕ)) : ℤ) = g v - (if v = x then 1 else 0) := by
    intro v
    split_ifs with h
    · subst h; rw [hxS]; push_cast [Nat.cast_sub hM]; ring
    · simp
  refine ⟨x, o1, hxS ▸ hM, ho1, hs1, fun v w hvw => ?_⟩
  rw [eta_rotO hB o1 hvw, ← eta_congr_of_sameOr hB hs1, ho1, hg'v, hg'v]
  have := hg v w hvw
  linarith

/-- If `η_{o'} - η_o` is the coboundary of a potential `g`, then `o'` is reached from `o` by
moves; induction on `Σ g`, rotating a first vertex of maximal potential (`pot_step`). -/
theorem moves_of_pot {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) :
    ∀ (N : ℕ) (o o' : Equiv.Perm (Fin (m + 1))) (g : Fin (m + 1) → ℕ), ∑ v, g v = N →
      (∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = (g v : ℤ) - g w) →
      Relation.ReflTransGen (OMove B) o o' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro o o' g hN hg
    by_cases hconst : ∀ v w, g v = g w
    · have hs : SameOr B o o' := sameOr_of_eta hB (fun v w hvw => by
        have := hg v w hvw; rw [hconst v w] at this; omega)
      exact (swaps_of_sameOr hB hs).mono fun _ _ h => Or.inr h
    obtain ⟨x, o1, hx1, ho1, hs1, hg'⟩ := pot_step hB hg hconst
    have hsum := sum_pot_step g hx1
    rw [hN] at hsum
    have hN1 : 1 ≤ N := by
      rw [← hN]; exact le_trans hx1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x))
    have hrest := ih (N - 1) (by omega) (rotO o1) o' _ hsum hg'
    exact ((swaps_of_sameOr hB hs1).mono fun _ _ h => Or.inr h).trans
      (Relation.ReflTransGen.head (Or.inl rfl) hrest)

/-! ### Closed walks and potentials -/

/-- The sum of `f` along consecutive pairs of a list. -/
def wsum (f : Fin n → Fin n → ℤ) : List (Fin n) → ℤ
  | [] => 0
  | [_] => 0
  | v :: w :: L => f v w + wsum f (w :: L)

@[simp] lemma wsum_nil (f : Fin n → Fin n → ℤ) : wsum f [] = 0 := rfl
@[simp] lemma wsum_single (f : Fin n → Fin n → ℤ) (v : Fin n) : wsum f [v] = 0 := rfl
@[simp] lemma wsum_cons_cons (f : Fin n → Fin n → ℤ) (v w : Fin n) (L : List (Fin n)) :
    wsum f (v :: w :: L) = f v w + wsum f (w :: L) := rfl

lemma wsum_split (f : Fin n → Fin n → ℤ) (L1 : List (Fin n)) (x : Fin n) (L2 : List (Fin n)) :
    wsum f (L1 ++ x :: L2) = wsum f (L1 ++ [x]) + wsum f (x :: L2) := by
  induction L1 with
  | nil => simp
  | cons a L1 ih =>
    cases L1 with
    | nil => simp
    | cons b L1 =>
      simp only [List.cons_append] at ih ⊢
      rw [wsum_cons_cons, wsum_cons_cons, ih]; ring

lemma wsum_eq_sum (f : Fin n → Fin n → ℤ) (t : Fin n) (T : List (Fin n)) :
    wsum f (t :: T) = ∑ i : Fin T.length, f ((t :: T).get i.castSucc) ((t :: T).get i.succ) := by
  induction T generalizing t with
  | nil => simp
  | cons u T ih =>
    rw [wsum_cons_cons, ih]
    erw [Fin.sum_univ_succ]
    congr 1

lemma cyc_sum (f : Fin n → Fin n → ℤ) (t : Fin n) (T : List (Fin n)) :
    ∑ i : Fin (T.length + 1), f ((t :: T).get i) ((t :: T).get (finRotate (T.length + 1) i)) =
      wsum f (t :: T) + f ((t :: T).getLast (List.cons_ne_nil _ _)) t := by
  rw [Fin.sum_univ_castSucc, wsum_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  · rw [finRotate_last, List.getLast_eq_getElem]
    simp

/-- A chord of a list cycle gives a decomposition. -/
lemma chord_decomp {α : Type*} (C : List α) {p q : ℕ} (hpq : p < q) (hq : q < C.length)
    (hnext : q ≠ p + 1) (hwrap : ¬ (p = 0 ∧ q = C.length - 1)) :
    ∃ A M Z : List α, C = A ++ C[p] :: M ++ C[q] :: Z ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) := by
  refine ⟨C.take p, (C.drop (p + 1)).take (q - p - 1), C.drop (q + 1), ?_, ?_, ?_⟩
  · have e1 : C.drop (p + 1) = (C.drop (p + 1)).take (q - p - 1) ++ C.drop q := by
      conv_lhs => rw [← List.take_append_drop (q - p - 1) (C.drop (p + 1))]
      rw [List.drop_drop]; congr 2; omega
    conv_lhs => rw [← List.take_append_drop p C, List.drop_eq_getElem_cons (by omega), e1,
      List.drop_eq_getElem_cons hq]
    simp
  · intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  · by_cases hp : p = 0
    · right; intro h; have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this; omega
    · left; intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this; omega

lemma chordless_of_list {B : Mat n} (hB : IsSkew B) {t : Fin n} {T : List (Fin n)}
    (hnd : (t :: T).Nodup) (h3 : 2 ≤ T.length) (hch : (t :: T).IsChain (fun a b => B a b ≠ 0))
    (hlast : B ((t :: T).getLast (List.cons_ne_nil _ _)) t ≠ 0)
    (hno : ¬ ∃ A M Z : List (Fin n), ∃ a b : Fin n,
      t :: T = A ++ a :: (M ++ b :: Z) ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) ∧ B a b ≠ 0) :
    IsChordlessCycle B (fun i : Fin (T.length + 1) => (t :: T).get i) where
  three := by omega
  inj := List.nodup_iff_injective_get.1 hnd
  adj i := by
    by_cases hi : i = Fin.last T.length
    · subst hi
      rw [finRotate_last]
      convert hlast using 2
      rw [List.getLast_eq_getElem]; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
      have := List.isChain_iff_getElem.1 hch j.val (by simp)
      simpa using this
  chordless i j hij h1 h2 := by
    by_contra hb
    apply hno
    have key : ∀ p q : Fin (T.length + 1), p < q → q ≠ finRotate _ p → p ≠ finRotate _ q →
        B ((t :: T).get p) ((t :: T).get q) ≠ 0 → ∃ A M Z : List (Fin n), ∃ a b : Fin n,
          t :: T = A ++ a :: (M ++ b :: Z) ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) ∧ B a b ≠ 0 := by
      intro p q hpq hq1 hq2 hb'
      have hpl : p < Fin.last _ := lt_of_lt_of_le hpq (Fin.le_last q)
      have hnext : q.val ≠ p.val + 1 := by
        intro e; apply hq1; rw [finRotate_apply]; ext; rw [Fin.val_add_one_of_lt hpl]; exact e
      have hwrap : ¬ (p.val = 0 ∧ q.val = (t :: T).length - 1) := by
        rintro ⟨e1, e2⟩; apply hq2
        have : q = Fin.last _ := Fin.ext (by simp only [List.length_cons] at e2; simp [e2])
        rw [this, finRotate_last]; ext; simp [e1]
      obtain ⟨A, M, Z, hC, hM, hAZ⟩ := chord_decomp (t :: T) (p := p.val) (q := q.val) hpq q.isLt
        hnext hwrap
      refine ⟨A, M, Z, _, _, ?_, hM, hAZ, by simpa using hb'⟩
      simp only [List.append_assoc, List.cons_append] at hC; exact hC
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h h1 h2 hb
    · exact key j i h h2 h1 (by rw [hB]; exact neg_ne_zero.2 hb)

lemma dup_decomp {L : List (Fin n)} (h : ¬ L.Nodup) :
    ∃ (A M Z : List (Fin n)) (x : Fin n), L = A ++ x :: (M ++ x :: Z) := by
  rw [List.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ L := List.count_pos_iff.1 (lt_trans zero_lt_one hx)
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hmem
  simp only [List.count_append, List.count_cons_self] at hx
  by_cases hu : 0 < List.count x u
  · obtain ⟨M, Z, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 hu)
    exact ⟨s, M, Z, x, rfl⟩
  · obtain ⟨A, M, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < List.count x s))
    exact ⟨A, M, u, x, by simp⟩

/-- **Closed walks.** If an antisymmetric `f` sums to zero around every chordless cycle, it sums to
zero along every closed walk (split at repeated vertices and at chords). -/
theorem closed_walk_zero {B : Mat n} (hB : IsSkew B) {f : Fin n → Fin n → ℤ}
    (hf : ∀ v w, f w v = -f v w)
    (hcyc : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
      ∑ i, f (w i) (w (finRotate ℓ i)) = 0) :
    ∀ (T : List (Fin n)) (v0 : Fin n), (v0 :: T).IsChain (fun a b => B a b ≠ 0) →
      (T = [] ∨ T.getLast? = some v0) → wsum f (v0 :: T) = 0 := by
  intro T
  induction hT : T.length using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro v0 hch hcl
  have hf0 : ∀ v, f v v = 0 := fun v => by have := hf v v; omega
  rcases T with _ | ⟨t, T⟩
  · rfl
  have hl : (t :: T).getLast? = some v0 := by
    rcases hcl with h | h
    · exact absurd h (List.cons_ne_nil _ _)
    · exact h
  have hlast : (t :: T).getLast (List.cons_ne_nil _ _) = v0 := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl; exact Option.some.inj hl
  obtain ⟨hlink, hchC⟩ := List.isChain_cons_cons.1 hch
  simp only [List.length_cons] at hT
  by_cases hnd : (t :: T).Nodup
  · rcases T with _ | ⟨u, T⟩
    · simp only [List.getLast_singleton] at hlast; subst hlast; simp [hf0]
    rcases T with _ | ⟨u2, T⟩
    · simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
      have := hf u t; simp only [wsum_cons_cons, wsum_single]; linarith
    by_cases hchord : ∃ A M Z : List (Fin n), ∃ a b : Fin n,
        t :: u :: u2 :: T = A ++ a :: (M ++ b :: Z) ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) ∧ B a b ≠ 0
    · obtain ⟨A, M, Z, a, b, hC, hM, hAZ, hab⟩ := hchord
      have hlen := congrArg List.length hC
      simp only [List.length_cons, List.length_append] at hlen hT
      have hMpos : 1 ≤ M.length := List.length_pos_iff.2 hM
      have hAZpos : 1 ≤ A.length + Z.length := by
        rcases hAZ with h | h
        · have := List.length_pos_iff.2 h; omega
        · have := List.length_pos_iff.2 h; omega
      rw [hC] at hch hl ⊢
      have hch' : ((v0 :: A) ++ a :: ((a :: M).tail ++ b :: Z)).IsChain
          (fun a b => B a b ≠ 0) := hch
      rw [List.isChain_split] at hch'
      obtain ⟨hcA, hcM⟩ := hch'
      have hcM' : ((a :: M) ++ b :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
      rw [List.isChain_split] at hcM'
      obtain ⟨hcM1, hcZ⟩ := hcM'
      have hba : B b a ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hab
      have h1 : wsum f (a :: (M ++ [b, a])) = 0 := by
        refine ih (M ++ [b, a]).length (by simp; omega) (M ++ [b, a]) rfl a ?_ (Or.inr (by simp))
        have : ((a :: M) ++ b :: [a]).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcM1, List.isChain_pair.2 hba⟩
        exact this
      have h2 : wsum f (v0 :: (A ++ a :: b :: Z)) = 0 := by
        refine ih (A ++ a :: b :: Z).length (by simp; omega) (A ++ a :: b :: Z) rfl v0 ?_
          (Or.inr ?_)
        · have : ((v0 :: A) ++ a :: b :: Z).IsChain (fun a b => B a b ≠ 0) := by
            rw [List.isChain_split, List.isChain_cons_cons]; exact ⟨hcA, hab, hcZ⟩
          exact this
        · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, List.getLast?_cons_cons,
            ← List.cons_append, List.getLast?_append_cons]
      have e1 : wsum f (v0 :: (A ++ a :: (M ++ b :: Z))) =
          wsum f ((v0 :: A) ++ [a]) + wsum f ((a :: M) ++ [b]) + wsum f (b :: Z) := by
        rw [show v0 :: (A ++ a :: (M ++ b :: Z)) = (v0 :: A) ++ a :: (M ++ b :: Z) from rfl,
          wsum_split f (v0 :: A) a (M ++ b :: Z),
          show a :: (M ++ b :: Z) = (a :: M) ++ b :: Z from rfl, wsum_split f (a :: M) b Z]; ring
      have e2 : wsum f (a :: (M ++ [b, a])) = wsum f ((a :: M) ++ [b]) + f b a := by
        rw [show a :: (M ++ [b, a]) = (a :: M) ++ b :: [a] from rfl, wsum_split f (a :: M) b [a]]
        simp
      have e3 : wsum f (v0 :: (A ++ a :: b :: Z)) =
          wsum f ((v0 :: A) ++ [a]) + f a b + wsum f (b :: Z) := by
        rw [show v0 :: (A ++ a :: b :: Z) = (v0 :: A) ++ a :: b :: Z from rfl,
          wsum_split f (v0 :: A) a (b :: Z), wsum_cons_cons]; ring
      rw [e1]; rw [e2] at h1; rw [e3] at h2; have := hf a b; linarith
    · have hcc := chordless_of_list hB hnd (by simp) hchC (by rw [hlast]; exact hlink) hchord
      have := hcyc _ _ hcc
      rw [cyc_sum, hlast] at this
      rw [wsum_cons_cons]; linarith
  · obtain ⟨A, M, Z, x, hC⟩ := dup_decomp hnd
    have hlen := congrArg List.length hC
    simp only [List.length_cons, List.length_append] at hlen
    rw [hC] at hch hl ⊢
    have hch' : ((v0 :: A) ++ x :: (M ++ x :: Z)).IsChain (fun a b => B a b ≠ 0) := hch
    rw [List.isChain_split] at hch'
    obtain ⟨hcA, hcM⟩ := hch'
    have hcM' : ((x :: M) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
    rw [List.isChain_split] at hcM'
    obtain ⟨hcM1, hcZ⟩ := hcM'
    have h1 : wsum f (x :: (M ++ [x])) = 0 :=
      ih (M ++ [x]).length (by simp; omega) (M ++ [x]) rfl x hcM1 (Or.inr (by simp))
    have h2 : wsum f (v0 :: (A ++ x :: Z)) = 0 := by
      refine ih (A ++ x :: Z).length (by simp; omega) (A ++ x :: Z) rfl v0 ?_ (Or.inr ?_)
      · have : ((v0 :: A) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcA, hcZ⟩
        exact this
      · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, ← List.cons_append,
          List.getLast?_append_cons]
    have e1 : wsum f (v0 :: (A ++ x :: (M ++ x :: Z))) =
        wsum f ((v0 :: A) ++ [x]) + wsum f ((x :: M) ++ [x]) + wsum f (x :: Z) := by
      rw [show v0 :: (A ++ x :: (M ++ x :: Z)) = (v0 :: A) ++ x :: (M ++ x :: Z) from rfl,
        wsum_split f (v0 :: A) x (M ++ x :: Z),
        show x :: (M ++ x :: Z) = (x :: M) ++ x :: Z from rfl, wsum_split f (x :: M) x Z]; ring
    have e3 : wsum f (v0 :: (A ++ x :: Z)) = wsum f ((v0 :: A) ++ [x]) + wsum f (x :: Z) := by
      rw [show v0 :: (A ++ x :: Z) = (v0 :: A) ++ x :: Z from rfl, wsum_split f (v0 :: A) x Z]
    rw [e1]; rw [e3] at h2
    have : wsum f (x :: (M ++ [x])) = wsum f ((x :: M) ++ [x]) := rfl
    linarith

lemma wsum_append_single (f : Fin n → Fin n → ℤ) (w : Fin n) :
    ∀ (X : List (Fin n)) (hX : X ≠ []), wsum f (X ++ [w]) = wsum f X + f (X.getLast hX) w
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: X, _ => by
    rw [List.cons_append, List.cons_append, wsum_cons_cons, wsum_cons_cons,
      show b :: (X ++ [w]) = (b :: X) ++ [w] from rfl,
      wsum_append_single f w (b :: X) (List.cons_ne_nil _ _), List.getLast_cons_cons]
    ring

lemma wsum_reverse (f : Fin n → Fin n → ℤ) (hf : ∀ v w, f w v = -f v w) :
    ∀ L : List (Fin n), wsum f L.reverse = -wsum f L
  | [] => by simp
  | [a] => by simp
  | a :: b :: L => by
    rw [List.reverse_cons, wsum_append_single f a _ (by simp), wsum_reverse f hf (b :: L),
      List.getLast_reverse, List.head_cons, wsum_cons_cons, hf]
    ring

/-- **Potentials.** If an antisymmetric `f` sums to zero around every chordless cycle, then
`f v w = g v - g w` on joined pairs for some `g`. -/
theorem exists_potential {B : Mat n} (hB : IsSkew B) {f : Fin n → Fin n → ℤ}
    (hf : ∀ v w, f w v = -f v w)
    (hcyc : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
      ∑ i, f (w i) (w (finRotate ℓ i)) = 0) :
    ∃ g : Fin n → ℤ, ∀ v w, B v w ≠ 0 → f v w = g v - g w := by
  classical
  set R : Fin n → Fin n → Prop := fun a b => B a b ≠ 0 with hR
  have hRs : ∀ a b, R a b → R b a := fun a b h => by
    simp only [hR] at *; rw [hB]; exact neg_ne_zero.2 h
  set S : Fin n → Finset (Fin n) := fun v => Finset.univ.filter fun u => Relation.ReflTransGen R u v
  have hS : ∀ v, (S v).Nonempty := fun v => ⟨v, by simp [S, Relation.ReflTransGen.refl]⟩
  set rt : Fin n → Fin n := fun v => (S v).min' (hS v)
  have hrt : ∀ v, Relation.ReflTransGen R (rt v) v := fun v => by
    have := Finset.min'_mem (S v) (hS v); simpa [S] using this
  have hrt_eq : ∀ v w, R v w → rt v = rt w := by
    intro v w hvw
    have e : S v = S w := by
      ext u; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.tail hvw, fun h => h.tail (hRs _ _ hvw)⟩
    simp only [rt]; congr 1
  choose P hP using fun v => List.exists_isChain_cons_of_relationReflTransGen (hrt v)
  refine ⟨fun v => -wsum f (rt v :: P v), fun v w hvw => ?_⟩
  have hrw := hrt_eq v w hvw
  obtain ⟨hcv, hlv⟩ := hP v
  obtain ⟨hcw, hlw⟩ := hP w
  -- the closed walk `rt → … → v → w → … → rt`
  set Y := (rt w :: P w).reverse with hY
  have hYne : Y ≠ [] := by simp [hY]
  have hYhead : Y.head hYne = w := by
    simp only [hY, List.head_reverse]; exact hlw
  have hYlast : Y.getLast hYne = rt v := by
    simp only [hY, List.getLast_reverse, List.head_cons]; exact hrw.symm
  obtain ⟨y, Y', hYc⟩ : ∃ y Y', Y = y :: Y' := List.exists_cons_of_ne_nil hYne
  have hyw : y = w := by rw [← hYhead]; simp [hYc]
  have hzero := closed_walk_zero hB hf hcyc (P v ++ Y) (rt v) ?_ ?_
  · rw [← List.cons_append, hYc, wsum_split, wsum_append_single f y _ (List.cons_ne_nil _ _),
      hlv, ← hYc, hY, wsum_reverse f hf, ← hrw, hyw] at hzero
    show f v w = -wsum f (rt v :: P v) - -wsum f (rt w :: P w)
    rw [← hrw]; linarith
  · have hcY : Y.IsChain R := by
      rw [hY, List.isChain_reverse]
      exact hcw.imp fun a b h => hRs a b h
    rw [← List.cons_append, List.isChain_append]
    refine ⟨hcv, hcY, fun x hx z hz => ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlv, Option.mem_some_iff] at hx
    rw [hYc, List.head?_cons, Option.mem_some_iff] at hz
    rw [← hx, ← hz, hyw]; exact hvw
  · right
    rw [List.getLast?_append, List.getLast?_eq_some_getLast hYne, hYlast]; rfl

/-! ### The theorem -/

/-- Moves from a coboundary: normalize the potential to be nonnegative and apply `moves_of_pot`. -/
theorem orderMoves_of_coboundary {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B)
    (o o' : Equiv.Perm (Fin (m + 1))) (g : Fin (m + 1) → ℤ)
    (hg : ∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = g v - g w) :
    Relation.ReflTransGen OrderMove (relabel o B) (relabel o' B) := by
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  set gN : Fin (m + 1) → ℕ := fun v => (g v - g v0).toNat
  have hgN : ∀ v, (gN v : ℤ) = g v - g v0 := fun v =>
    Int.toNat_of_nonneg (by linarith [hv0 v (Finset.mem_univ _)])
  have hmoves := moves_of_pot hB _ o o' gN rfl (fun v w hvw => by
    rw [hgN, hgN, hg v w hvw]; ring)
  have key : ∀ o1 o2, OMove B o1 o2 → OrderMove (relabel o1 B) (relabel o2 B) := by
    rintro o1 o2 (rfl | ⟨a, b, hab, h0, rfl⟩)
    · exact OrderMove.rotate _
    · exact OrderMove.swap _ a b hab h0
  have hmap : ∀ o2, Relation.ReflTransGen (OMove B) o o2 →
      Relation.ReflTransGen OrderMove (relabel o B) (relabel o2 B) := by
    intro o2 h2
    induction h2 with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (key _ _ h)
  exact hmap o' hmoves

/-- **[FN, Thm 2.14]** (with `H₁` generated by chordless cycles): linear orders with equal winding
numbers on all chordless cycles are related by rotations and exchanges of adjacent unjoined
vertices. -/
theorem fn_wiggle {m : ℕ} (B : Mat (m + 1)) (hB : IsSkew B) (o o' : Equiv.Perm (Fin (m + 1)))
    (h : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w) :
    Relation.ReflTransGen OrderMove (relabel o B) (relabel o' B) := by
  obtain ⟨g, hg⟩ := exists_potential hB (f := fun v w => eta B o' v w - eta B o v w)
    (fun v w => by
      show eta B o' w v - eta B o w v = -(eta B o' v w - eta B o v w)
      rw [eta_anti hB o' v w, eta_anti hB o v w]; ring)
    (fun ℓ w hw => by
      have := h ℓ w hw
      rw [wind_eq_sum_eta, wind_eq_sum_eta] at this
      rw [Finset.sum_sub_distrib]; linarith)
  exact orderMoves_of_coboundary hB o o' g hg

end QuiverMutation
