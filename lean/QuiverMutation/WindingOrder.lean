import QuiverMutation.Wiggle
import Mathlib.Data.Fin.Tuple.Sort

/-!
# One element of `Λ(B)` from difference constraints (writeup Proposition `windingorder`)

Let `κ` be an antisymmetric integer cochain on the vertex pairs (its values on joined pairs are
what matters). Its *period* on a cycle is the sum of `κ` along the cycle.

* **Soundness of step (3)** (`windingorder_sound`): if the periods of `κ` on all chordless cycles
  are the targets of `Λ(B)` (`1`/`-1` on forward/backward oriented cycles, `0` otherwise) and
  integers `Y` satisfy `1 ≤ Y_v - Y_u + Nκ_uv ≤ N - 1` on every arrow `u → v`, then sorting the
  vertices by `Y_v mod N` gives an order in `Λ(B)`: its wrap cochain is `κ` plus a coboundary.
* **Completeness of step (3)** (`windingorder_complete`): if `Λ(B) ≠ ∅` and `κ` has these periods,
  then such `Y` exist for `N = n + 1` (`Y_v = π(v) + 1 - N g(v)` with `g` from `exists_potential`).

Step (2) of the writeup (computing `κ` from a `GF(2)`-basis of chordless cycles by solving over `ℚ`)
is not formalized; the statements above take the periods of `κ` on all chordless cycles as
hypothesis.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The period of a cochain on a cycle. -/
def period (κ : Fin n → Fin n → ℤ) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  ∑ i, κ (w i) (w (finRotate ℓ i))

/-- The winding number required by `Λ(B)`. -/
def windTarget (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  if IsFwd B w then 1 else if IsBwd B w then -1 else 0

lemma sum_rot_sub {ℓ : ℕ} (q : Fin ℓ → ℤ) : ∑ i, (q (finRotate ℓ i) - q i) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate ℓ) q, sub_self]

/-- The order obtained by sorting the vertices by a key. -/
noncomputable def sortOrder (key : Fin n → ℕ) : Equiv.Perm (Fin n) := Tuple.sort key

lemma opos_sortOrder_lt {key : Fin n → ℕ} {u v : Fin n} (h : key u < key v) :
    opos (sortOrder key) u < opos (sortOrder key) v := by
  by_contra hle
  push Not at hle
  have hm := Tuple.monotone_sort key (show (sortOrder key).symm v ≤ (sortOrder key).symm u from
    Fin.le_def.2 hle)
  simp only [sortOrder, Function.comp_apply, Equiv.apply_symm_apply] at hm
  exact absurd h (not_lt.2 hm)

/-- **Proposition `windingorder`**, soundness of step (3). -/
theorem windingorder_sound {B : Mat n} (hB : IsSkew B) (κ : Fin n → Fin n → ℤ)
    (hanti : ∀ v w, κ w v = -κ v w)
    (hper : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → period κ w = windTarget B w)
    {N : ℤ} (hN : 0 < N) (Y : Fin n → ℤ)
    (hY : ∀ u v, 0 < B u v → 1 ≤ Y v - Y u + N * κ u v ∧ Y v - Y u + N * κ u v ≤ N - 1) :
    InLambda B (sortOrder fun v => (Y v % N).toNat * n + v.val) := by
  set key : Fin n → ℕ := fun v => (Y v % N).toNat * n + v.val
  set o := sortOrder key
  set q : Fin n → ℤ := fun v => Y v / N
  have hx0 : ∀ v, 0 ≤ Y v % N := fun v => Int.emod_nonneg _ hN.ne'
  have hxN : ∀ v, Y v % N < N := fun v => Int.emod_lt_of_pos _ hN
  have hYd : ∀ v, Y v = Y v % N + N * q v := fun v => (Int.emod_add_mul_ediv (Y v) N).symm
  -- a smaller residue gives an earlier position
  have hkey : ∀ u v, Y u % N < Y v % N → opos o u < opos o v := by
    intro u v h
    apply opos_sortOrder_lt
    have h1 : (Y u % N).toNat + 1 ≤ (Y v % N).toNat := by
      have := hx0 u; have := hx0 v; omega
    have hu := u.isLt
    simp only [key]
    nlinarith
  -- the wrap cochain on arrows
  have harrow : ∀ u v, 0 < B u v → eta B o u v = κ u v + q v - q u := by
    intro u v huv
    obtain ⟨h1, h2⟩ := hY u v huv
    set m := q v - q u + κ u v with hm
    have hexp : Y v - Y u + N * κ u v = (Y v % N - Y u % N) + N * m := by
      rw [hm]; linear_combination hYd v - hYd u
    rw [hexp] at h1 h2
    have hm0 : 0 ≤ m := by
      by_contra hneg; push Not at hneg
      have : N * m ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) hN.le
      have := hx0 u; have := hx0 v; have := hxN u; have := hxN v; linarith
    have hm1 : m ≤ 1 := by
      by_contra hbig; push Not at hbig
      have : N * 2 ≤ N * m := mul_le_mul_of_nonneg_left (by omega) hN.le
      have := hx0 u; have := hx0 v; have := hxN u; have := hxN v; linarith
    have hne : u ≠ v := ne_of_joined hB huv.ne'
    unfold eta
    simp only [huv, true_and, not_lt_of_gt huv, false_and, if_false, sub_zero]
    rcases (show m = 0 ∨ m = 1 by omega) with h0 | h0
    · rw [h0, mul_zero, add_zero] at h1
      have := hkey u v (by omega)
      rw [if_neg (by omega)]; omega
    · rw [h0, mul_one] at h2
      have := hkey v u (by omega)
      rw [if_pos this]; omega
  have hjoined : ∀ u v, B u v ≠ 0 → eta B o u v = κ u v + q v - q u := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · have hvu : 0 < B v u := by rw [hB]; linarith
      rw [eta_anti hB o, harrow v u hvu, hanti v u]; ring
    · exact harrow u v h
  intro ℓ w hw
  rw [wind_eq_sum_eta, ← windTarget, ← hper ℓ w hw]
  have e : ∑ i, eta B o (w i) (w (finRotate ℓ i)) =
      period κ w + ∑ i, (q (w (finRotate ℓ i)) - q (w i)) := by
    rw [period, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hjoined _ _ (hw.adj i)]; ring
  rw [e, sum_rot_sub (fun i => q (w i)), add_zero]

/-- **Proposition `windingorder`**, completeness of step (3). -/
theorem windingorder_complete {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (ho : InLambda B o) (κ : Fin n → Fin n → ℤ) (hanti : ∀ v w, κ w v = -κ v w)
    (hper : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → period κ w = windTarget B w) :
    ∃ Y : Fin n → ℤ, ∀ u v, 0 < B u v →
      1 ≤ Y v - Y u + (n + 1) * κ u v ∧ Y v - Y u + (n + 1) * κ u v ≤ n := by
  obtain ⟨g, hg⟩ := exists_potential hB (f := fun v w => eta B o v w - κ v w)
    (fun v w => by
      show eta B o w v - κ w v = -(eta B o v w - κ v w)
      rw [eta_anti hB o v w, hanti v w]; ring)
    (fun ℓ w hw => by
      have h1 := ho ℓ w hw
      have h2 := hper ℓ w hw
      rw [wind_eq_sum_eta] at h1
      rw [Finset.sum_sub_distrib, h1, ← windTarget, ← h2, period, sub_self])
  refine ⟨fun v => (opos o v : ℤ) + 1 - (n + 1) * g v, fun u v huv => ?_⟩
  have hd := hg u v huv.ne'
  simp only at hd
  have hne : u ≠ v := ne_of_joined hB huv.ne'
  have hpos : opos o u ≠ opos o v := fun e => hne (opos_injective o e)
  have hu := opos_lt o u; have hv := opos_lt o v
  have hexp : ((opos o v : ℤ) + 1 - (n + 1) * g v) - ((opos o u : ℤ) + 1 - (n + 1) * g u) +
      (n + 1) * κ u v = ((opos o v : ℤ) - opos o u) + (n + 1) * (g u - g v + κ u v) := by ring
  rw [hexp, show g u - g v + κ u v = eta B o u v by linarith]
  unfold eta
  simp only [huv, true_and, not_lt_of_gt huv, false_and, if_false, sub_zero]
  split_ifs with h
  · constructor <;> omega
  · constructor <;> omega

end QuiverMutation
