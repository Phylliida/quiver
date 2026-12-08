import QuiverMutation.GIUp.Twist
import QuiverMutation.DecideTop

/-!
# Rooted canonical forms of acyclic quivers

`canonC R v` pushes down sources: while some source `u ≠ v` exists, reflect at it (it becomes a sink); at most
`n²` rounds. For a connected skew `R` the result has `v` as its only possible source (`canonC_sources`): along
the run the push counts form a twist with `p v = 0` and `|p x - p y| ≤ 1` on edges, so `p ≤ n` on the
component of `v` (`tw_le_iter`), and `n²` pushes are impossible. The result is reached from `R` by reflections
(`canonC_refl`), so it is acyclic if `R` is (`canonC_ranked`). Together with `eq_of_tw`: each reflection class
of connected acyclic quivers contains exactly one quiver with `v` as its only source (a rooted normal form for
source-to-sink flips; cf. O. Pretzel, *On reorienting graphs by pushing down maximal vertices*, Order 3 (1986), and
E. Gioan, *Enumerating degree sequences in digraphs and a cycle–cocycle reversing system*, European J. Combin. 28
(2007)). The proof here is self-contained.

Cost model as in `DecideCost.lean`: one round scans the `n` vertices (an index test and `n` sign tests each) and
mutates (`12` operations per entry): `cPush n = n (n + 1) + 12 n²`.
-/

namespace QuiverMutation

namespace GIUp

open Matrix CKFin Costed

variable {n : ℕ}

/-- `u ≠ v` and `u` is a source. -/
def srcB (M : Mat n) (v u : Fin n) : Bool := decide (u ≠ v ∧ IsSource M u)

/-- The steps of one round. -/
def cPush (n : ℕ) : ℕ := n * (n + 1) + 12 * n * n

/-- Push down sources other than `v`, at most `f` rounds. -/
def pushC (v : Fin n) : ℕ → Mat n → Costed (Mat n)
  | 0, M => pure M
  | f + 1, M => do
    tick (cPush n)
    match (List.finRange n).find? (srcB M v) with
    | none => pure M
    | some u => pushC v f (mutate u M)

/-- **The canonical form rooted at `v`**: `n²` rounds of pushing. -/
def canonC (R : Mat n) (v : Fin n) : Costed (Mat n) := pushC v (n * n) R

lemma pushC_val_zero (v : Fin n) (M : Mat n) : (pushC v 0 M).val = M := rfl

lemma pushC_val_none (v : Fin n) (f : ℕ) (M : Mat n) (h : (List.finRange n).find? (srcB M v) = none) :
    (pushC v (f + 1) M).val = M := by
  simp [pushC, h]

lemma pushC_val_some (v : Fin n) (f : ℕ) (M : Mat n) {u : Fin n}
    (h : (List.finRange n).find? (srcB M v) = some u) :
    (pushC v (f + 1) M).val = (pushC v f (mutate u M)).val := by
  simp [pushC, h]

lemma srcB_spec {M : Mat n} {v u : Fin n} (h : srcB M v u = true) : u ≠ v ∧ IsSource M u := by
  simpa [srcB] using h

/-- The run consists of reflections. -/
theorem pushC_refl (v : Fin n) : ∀ f (M : Mat n), Relation.ReflTransGen ReflStep M (pushC v f M).val := by
  intro f
  induction f with
  | zero => intro M; exact .refl
  | succ f ih =>
    intro M
    cases h : (List.finRange n).find? (srcB M v) with
    | none => rw [pushC_val_none v f M h]
    | some u =>
      rw [pushC_val_some v f M h]
      obtain ⟨-, hsrc⟩ := srcB_spec (List.find?_some h)
      exact Relation.ReflTransGen.head ⟨u, Or.inl hsrc, rfl⟩ (ih _)

lemma sum_bump (p : Fin n → ℤ) (u : Fin n) :
    ∑ x, (if x = u then p x + 1 else p x) = ∑ x, p x + 1 := by
  have : ∀ x, (if x = u then p x + 1 else p x) = p x + if x = u then 1 else 0 := by
    intro x; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The fuel invariant**: either the run stopped with no source other than `v`, or every round pushed. -/
theorem pushC_fuel {R : Mat n} (hR : IsSkew R) (v : Fin n) :
    ∀ f (M : Mat n) (p : Fin n → ℤ), IsSkew M → Tw R M p → p v = 0 → (∀ x, 0 ≤ p x) →
      (∀ u, IsSource (pushC v f M).val u → u = v) ∨
      ∃ p', Tw R (pushC v f M).val p' ∧ p' v = 0 ∧ (∀ x, 0 ≤ p' x) ∧ (∑ x, p x) + f ≤ ∑ x, p' x := by
  intro f
  induction f with
  | zero =>
    intro M p _ htw hv hnn
    exact Or.inr ⟨p, htw, hv, hnn, by simp⟩
  | succ f ih =>
    intro M p hM htw hv hnn
    cases h : (List.finRange n).find? (srcB M v) with
    | none =>
      left
      rw [pushC_val_none v f M h]
      intro u hu
      by_contra hne
      have := List.find?_eq_none.1 h u (List.mem_finRange u)
      simp [srcB, hne, hu] at this
    | some u =>
      rw [pushC_val_some v f M h]
      obtain ⟨hne, hsrc⟩ := srcB_spec (List.find?_some h)
      have htw' := tw_source hR hM htw hsrc
      have hv' : (fun x => if x = u then p x + 1 else p x) v = 0 := by
        simp only [if_neg (Ne.symm hne)]; exact hv
      have hnn' : ∀ x, 0 ≤ (fun x => if x = u then p x + 1 else p x) x := by
        intro x; simp only; split_ifs <;> linarith [hnn x]
      rcases ih (mutate u M) _ (mutate_isSkew hM) htw' hv' hnn' with h1 | ⟨p', h1, h2, h3, h4⟩
      · exact Or.inl h1
      · refine Or.inr ⟨p', h1, h2, h3, ?_⟩
        rw [sum_bump] at h4
        push_cast; linarith

/-- On an edge the push counts differ by at most one. -/
lemma tw_adj {R M : Mat n} (hR : IsSkew R) {p : Fin n → ℤ} (h : Tw R M p) {x y : Fin n} (hxy : R x y ≠ 0) :
    p y ≤ p x + 1 := by
  rcases lt_or_gt_of_ne hxy with hneg | hpos
  · have hyx : 0 < R y x := by have := hR x y; omega
    rcases (h y x).2 hyx with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  · rcases (h x y).2 hpos with ⟨e, -⟩ | ⟨e, -⟩ <;> omega

/-- Push counts grow at most by one per round of neighbours. -/
lemma tw_le_iter {R M : Mat n} (hR : IsSkew R) {p : Fin n → ℤ} (h : Tw R M p) (v : Fin n) :
    ∀ k, ∀ x ∈ (Comp.stepS R)^[k] {v}, p x ≤ p v + k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id, Finset.mem_singleton] at hx
    rw [hx]; simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have := ih x hx; push_cast; linarith
    · obtain ⟨-, y, hy, hyx⟩ := Finset.mem_filter.1 hx
      have h1 := ih y hy
      have h2 := tw_adj hR h hyx
      push_cast; linarith

lemma mem_closure_of_connected {R : Mat n} (hc : IsConnected R) (v x : Fin n) : x ∈ Comp.closure R v := by
  induction hc v x with
  | refl => exact Comp.mem_closure_self R v
  | tail _ hadj ih => exact Comp.closure_adj ih hadj

/-- **The canonical form has `v` as its only possible source** (connected skew input). -/
theorem canonC_sources {R : Mat n} (hR : IsSkew R) (hc : IsConnected R) (v : Fin n) :
    ∀ u, IsSource (canonC R v).val u → u = v := by
  rcases pushC_fuel hR v (n * n) R 0 hR (tw_refl R) rfl (fun _ => le_refl 0) with h | ⟨p', htw, hv, hnn, hsum⟩
  · exact h
  · exfalso
    have hb : ∀ x, p' x ≤ n := fun x => by
      have := tw_le_iter hR htw v n x (mem_closure_of_connected hc v x)
      rw [hv] at this; simpa using this
    have hn : 1 ≤ n := by have := v.isLt; omega
    have hsplit := Finset.add_sum_erase Finset.univ p' (Finset.mem_univ v)
    have hle : ∑ x ∈ Finset.univ.erase v, p' x ≤ ∑ _x ∈ Finset.univ.erase v, (n : ℤ) :=
      Finset.sum_le_sum fun x _ => hb x
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hle
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast [Nat.cast_sub hn]; ring
    rw [hcast] at hle
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at hsum
    push_cast at hsum
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- The canonical form is reached by reflections. -/
theorem canonC_refl (R : Mat n) (v : Fin n) : Relation.ReflTransGen ReflStep R (canonC R v).val :=
  pushC_refl v _ R

theorem canonC_isSkew {R : Mat n} (hR : IsSkew R) (v : Fin n) : IsSkew (canonC R v).val :=
  isSkew_of_reflTransGen hR (canonC_refl R v)

theorem canonC_ranked {R : Mat n} (hR : IsSkew R) (hr : Ranked R) (v : Fin n) : Ranked (canonC R v).val :=
  ranked_of_reflTransGen hR hr (canonC_refl R v)

/-- Reflections do not change absolute values of entries. -/
theorem canonC_abs {R : Mat n} (hR : IsSkew R) (v : Fin n) (i j : Fin n) :
    |(canonC R v).val i j| = |R i j| :=
  (Inv.reflTransGen_abs hR (canonC_refl R v)).2 i j

lemma cost_pushC_le (v : Fin n) : ∀ f (M : Mat n), (pushC v f M).cost ≤ f * cPush n := by
  intro f
  induction f with
  | zero => intro M; simp [pushC]
  | succ f ih =>
    intro M
    simp only [pushC, cost_bind, cost_tick]
    split
    · simp only [cost_pure]; nlinarith
    · next u _ => have := ih (mutate u M); nlinarith

/-- **The cost of a canonical form**: `n² (n (n + 1) + 12 n²)` steps. -/
theorem cost_canonC_le (R : Mat n) (v : Fin n) : (canonC R v).cost ≤ n * n * cPush n :=
  cost_pushC_le v _ R

end GIUp

end QuiverMutation
