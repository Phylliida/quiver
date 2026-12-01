import Mathlib

/-!
# The Euler count behind the weak Greendlinger lemma (gate, part 1)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §1. Counting data of a (diagram) map: finite vertices `V`, edges `E`
(darts `E × Bool`), faces `F` with a distinguished outer face; `head d` is the vertex at the end of the dart `d`,
`face d` the face whose boundary contains `d`.

* `deg head v`: number of darts ending at `v`;
* `corners head face f`: number of darts of `∂f` ending at a vertex of degree `≥ 3` (the number of arcs of `f`);
* **`euler_count_false`**: Euler's formula `V + F = E + 2`, all degrees `≥ 2` and `corners f ≥ 7` for every inner
  face are contradictory.

Used with a reduced C′(1/6) diagram whose boundary is a single syllable (no isolated vertices, no spurs, inner faces
with ≥ 7 arcs), this shows that such a diagram cannot exist, which gives the embedding of the free factors.
-/

namespace SmallCancel

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]

/-- The degree of a vertex: the number of darts ending at it. -/
def deg (head : E × Bool → V) (v : V) : ℕ := (Finset.univ.filter fun d => head d = v).card

/-- The number of darts of `∂f` ending at a vertex of degree `≥ 3`. -/
def corners (head : E × Bool → V) (face : E × Bool → F) (f : F) : ℕ :=
  (Finset.univ.filter fun d => face d = f ∧ 3 ≤ deg head (head d)).card

theorem sum_deg (head : E × Bool → V) : ∑ v, deg head v = 2 * Fintype.card E := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (E × Bool)))
    (t := (Finset.univ : Finset V)) (f := head) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h
  rw [mul_comm, h]
  rfl

theorem sum_corners (head : E × Bool → V) (face : E × Bool → F) :
    ∑ f, corners head face f = ∑ v, if 3 ≤ deg head v then deg head v else 0 := by
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun d : E × Bool => 3 ≤ deg head (head d))
    (t := (Finset.univ : Finset F)) (f := face) (fun _ _ => Finset.mem_univ _)
  have h2 := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun d : E × Bool => 3 ≤ deg head (head d))
    (t := (Finset.univ : Finset V)) (f := head) (fun _ _ => Finset.mem_univ _)
  have e1 : ∑ f, corners head face f =
      ∑ f, ((Finset.univ.filter fun d : E × Bool => 3 ≤ deg head (head d)).filter
        fun d => face d = f).card := by
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [corners, Finset.filter_filter, and_comm]
  have e2 : ∀ v, ((Finset.univ.filter fun d : E × Bool => 3 ≤ deg head (head d)).filter
      fun d => head d = v).card = if 3 ≤ deg head v then deg head v else 0 := by
    intro v
    rw [Finset.filter_filter]
    split_ifs with hv
    · simp only [deg]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro d - ⟨h3, rfl⟩
      exact hv h3
  rw [e1, ← h1, h2]
  exact Finset.sum_congr rfl fun v _ => e2 v

/-- **The Euler count**: Euler's formula, all vertex degrees `≥ 2`, and at least 7 corners on every inner face
are contradictory. -/
theorem euler_count_false (head : E × Bool → V) (face : E × Bool → F) (outer : F)
    (heuler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (hdeg : ∀ v, 2 ≤ deg head v) (hcorner : ∀ f, f ≠ outer → 7 ≤ corners head face f) : False := by
  set a := deg head with ha
  set S₃ := ∑ v, if 3 ≤ a v then a v else 0 with hS₃
  set V₃ := (Finset.univ.filter fun v => 3 ≤ a v).card with hV₃
  set V₂ := (Finset.univ.filter fun v => ¬ 3 ≤ a v).card with hV₂
  have hV : Fintype.card V = V₃ + V₂ := by
    rw [hV₃, hV₂, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsplit : ∑ v, a v = S₃ + 2 * V₂ := by
    have : ∀ v, a v = (if 3 ≤ a v then a v else 0) + (if 3 ≤ a v then 0 else 2) := by
      intro v
      have := hdeg v
      split_ifs <;> omega
    have h2 : ∑ v, (if 3 ≤ a v then 0 else 2) = 2 * V₂ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, zero_add, mul_comm]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, ← hS₃, h2]
  have h3V : 3 * V₃ ≤ S₃ := by
    have : ∑ v, (if 3 ≤ a v then 3 else 0) ≤ S₃ :=
      Finset.sum_le_sum fun v _ => by split_ifs with h <;> omega
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, add_zero] at this
    rw [hV₃]; linarith
  have hF : 7 * (Fintype.card F - 1) ≤ S₃ := by
    have h1 : ∑ f, (if f = outer then 0 else 7) ≤ ∑ f, corners head face f :=
      Finset.sum_le_sum fun f _ => by split_ifs with h <;> [omega; exact hcorner f h]
    rw [sum_corners] at h1
    have h2 : ∑ f, (if f = outer then 0 else 7) = 7 * (Fintype.card F - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, zero_add, mul_comm]
      congr 1
      rw [Finset.filter_ne' Finset.univ outer, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    rw [← h2]; exact h1
  have hE := sum_deg head
  rw [← ha] at hE
  have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.2 ⟨outer⟩
  omega

end SmallCancel
