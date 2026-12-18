import QuiverMutation.Paper.Order.Pencil

/-!
# Paper Example 4.4 (ex:pencil), for every `m ≥ 1`

`Q_m` is the oriented triangle `1 →(2m+2) 2 →(2) 3 →(2m) 1` (vertices `0, 1, 2 : Fin 3`). The
spanning tree of the construction of Lemma 4.3 (BFS from vertex `1`) has the edges `1–2`, `1–3`; the
only arrow off the tree is `2 → 3`, its fundamental cycle `2 → 3 → 1 → 2` is a chordless oriented
triangle traversed along its arrows, so `k_23 = 1` (and `k_12 = k_31 = 0`), `M(t)` is the displayed
matrix and `f(t) = (1+t)(t² - 6t + 1)`, whose largest real root is `ρ = 3 + 2√2` for every `m`.

The exponents `coeff (Q_m)` depend only on the sign pattern of `Q_m` (`coeff_congr`), so they are
those of `Q_1`, computed by `decide`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {k : ℕ}

/-- The quiver `Q_m`: `1 →(2m+2) 2 →(2) 3 →(2m) 1`. -/
def Qm44 (m : ℕ) : Mat 3 := !![0, 2 * m + 2, -(2 * m); -(2 * m + 2), 0, 2; 2 * m, -2, 0]

/-- Two exchange matrices with the same sign pattern. -/
def SamePattern {n : ℕ} (B B' : Mat n) : Prop :=
  ∀ i j, (0 < B i j ↔ 0 < B' i j) ∧ (B i j < 0 ↔ B' i j < 0)

section Congr

variable {B B' : Mat (k + 1)} (h : SamePattern B B')
include h

lemma SamePattern.ne (i j : Fin (k + 1)) : B i j ≠ 0 ↔ B' i j ≠ 0 := by
  have := h i j; constructor <;> intro h1 <;> rcases lt_or_gt_of_ne h1 with h2 | h2
  · exact (this.2.1 h2).ne
  · exact (this.1.1 h2).ne'
  · exact (this.2.2 h2).ne
  · exact (this.1.2 h2).ne'

lemma SamePattern.eq0 (i j : Fin (k + 1)) : B i j = 0 ↔ B' i j = 0 := by
  have := h.ne i j; tauto

open Dyadic.Wind in
lemma visit_congr (x : Fin (k + 1)) (st : BState (k + 1)) : visit B x st = visit B' x st := by
  unfold visit
  congr 1
  funext st y
  simp only [h.ne x y]

open Dyadic.Wind in
lemma bfsLoop_congr (f : ℕ) (st : BState (k + 1)) : bfsLoop B f st = bfsLoop B' f st := by
  induction f generalizing st with
  | zero => rfl
  | succ f ih =>
    simp only [bfsLoop]
    split
    · rfl
    · rw [visit_congr h, ih]

open Dyadic.Wind in
lemma bfs_congr : bfs B = bfs B' := bfsLoop_congr h _ _

open Dyadic.Wind in
lemma findChordP_congr (c : List (Fin (k + 1))) : findChordP B c = findChordP B' c := by
  unfold findChordP
  simp only [h.ne]

open Dyadic.Wind in
lemma target_congr (c : List (Fin (k + 1))) : target B c = target B' c := by
  unfold target
  simp only [(h _ _).1, (h _ _).2]

lemma splitSum_congr (f : ℕ) (c : List (Fin (k + 1))) :
    Plane.Laurent.splitSum B f c = Plane.Laurent.splitSum B' f c := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    simp only [Plane.Laurent.splitSum, findChordP_congr h]
    split
    · rw [target_congr h]
    · rw [ih, ih]

lemma lower_congr (a b : Fin (k + 1)) : Plane.Laurent.lower B a b = Plane.Laurent.lower B' a b := by
  unfold Plane.Laurent.lower
  simp only [bfs_congr h, splitSum_congr h]

/-- The exponents of Lemma 4.3 depend only on the sign pattern. -/
lemma coeff_congr (i j : Fin (k + 1)) : Plane.Laurent.coeff B i j = Plane.Laurent.coeff B' i j := by
  unfold Plane.Laurent.coeff
  simp only [h.eq0 i j, lower_congr h]

end Congr

lemma Qm_pattern (m : ℕ) (hm : 1 ≤ m) : SamePattern (Qm44 m) (Qm44 1) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Qm44] <;> omega

lemma Qm44_skew (m : ℕ) : IsSkew (Qm44 m) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Qm44]

lemma Qm1_coeff : Plane.Laurent.coeff (Qm44 1) =
    !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma Qm_coeff (m : ℕ) (hm : 1 ≤ m) : Plane.Laurent.coeff (Qm44 m) = !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
  ext i j; rw [coeff_congr (Qm_pattern m hm), Qm1_coeff]

lemma root_le_of_cubic {t : ℝ} (h : (1 + t) * (t ^ 2 - 6 * t + 1) = 0) : t ≤ 3 + 2 * √2 := by
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  by_contra hc
  push Not at hc
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < t ^ 2 - 6 * t + 1 := by nlinarith
  have := mul_pos h1 h2
  linarith

/-- **Example 4.4 (ex:pencil).** For every `m ≥ 1`: the spanning tree of the construction has the
edges `1–2` and `1–3`; the fundamental cycle `2 → 3 → 1 → 2` of the only arrow `2 → 3` off the tree
is a chordless triangle oriented along its arrows; `k_12 = k_31 = 0`, `k_23 = 1`;
`M(t) = [[1+t, -2m-2, -2mt], [-(2m+2)t, 1+t, 2t], [-2m, 2, 1+t]]`;
`f(t) = (1+t)(t² - 6t + 1)`; so the largest real root of `f` is `ρ = 3 + 2√2` for every `m`. -/
theorem ex_4_4 (m : ℕ) (hm : 1 ≤ m) :
    (Dyadic.Wind.bfs (Qm44 m)).par 1 = some 0 ∧ (Dyadic.Wind.bfs (Qm44 m)).par 2 = some 0 ∧
    IsChordlessCycle (Qm44 m) ![1, 2, 0] ∧ IsFwd (Qm44 m) ![1, 2, 0] ∧
    Plane.Laurent.coeff (Qm44 m) 0 1 = 0 ∧ Plane.Laurent.coeff (Qm44 m) 2 0 = 0 ∧
    Plane.Laurent.coeff (Qm44 m) 1 2 = 1 ∧
    (∀ t : ℝ, pencilM (Qm44 m) (Plane.Laurent.coeff (Qm44 m)) t =
      !![1 + t, -(2 * m + 2), -(2 * m) * t; -(2 * m + 2) * t, 1 + t, 2 * t; -(2 * m), 2, 1 + t]) ∧
    (∀ t : ℝ, fPen (Qm44 m) t = (1 + t) * (t ^ 2 - 6 * t + 1)) ∧
    fPen (Qm44 m) (3 + 2 * √2) = 0 ∧ ∀ t : ℝ, fPen (Qm44 m) t = 0 → t ≤ 3 + 2 * √2 := by
  have hc := Qm_coeff m hm
  have hpen : ∀ t : ℝ, pencilM (Qm44 m) (Plane.Laurent.coeff (Qm44 m)) t =
      !![1 + t, -(2 * m + 2), -(2 * m) * t; -(2 * m + 2) * t, 1 + t, 2 * t; -(2 * m), 2, 1 + t] := by
    intro t
    rw [hc]
    have a1 : ¬ (2 * (m:ℤ) + 2 ≤ 0) := by omega
    have a2 : ¬ (2 * (m:ℤ) < 0) := by omega
    have a3 : 0 < m := by omega
    have a4 : ¬ (2 * (m:ℤ) < -2) := by omega
    have a5 : (-2 : ℤ) < 2 * m := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pencilM, Qm44, a1, a2, a3, a4, a5] <;> ring
  have hf : ∀ t : ℝ, fPen (Qm44 m) t = (1 + t) * (t ^ 2 - 6 * t + 1) := by
    intro t; rw [fPen, hpen, det_fin_three]; simp; ring
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_, by rw [hc]; rfl, by rw [hc]; rfl, by rw [hc]; rfl, hpen, hf, ?_,
    fun t ht => root_le_of_cubic (by rw [← hf]; exact ht)⟩
  · rw [bfs_congr (Qm_pattern m hm)]; decide
  · rw [bfs_congr (Qm_pattern m hm)]; decide
  · have hp := Qm_pattern m hm
    refine ⟨le_rfl, by decide, fun i => (hp.ne _ _).2 ?_, fun i j h1 h2 h3 => ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd (by decide) h2 |
        exact absurd (by decide) h3
  · have hp := Qm_pattern m hm
    intro i; refine (hp _ _).1.2 ?_; fin_cases i <;> decide
  · rw [hf]
    have h0 : (3 + 2 * √2) ^ 2 - 6 * (3 + 2 * √2) + 1 = (0 : ℝ) := by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [h0, mul_zero]

end QuiverMutation.Paper
