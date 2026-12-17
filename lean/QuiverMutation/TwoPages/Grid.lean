import QuiverMutation.Plane.Cuts

/-! The short proof, §4. No computation of wall positions, nor of a
logarithm or algebraic extension of the input field, is needed. -/
namespace QuiverMutation.TwoPages
open Plane
variable {n : ℕ} {Q : Mat n} {r a : ℝ}

noncomputable def step (n : ℕ) (r : ℝ) : ℝ := (r^2-1)/(n+2:ℝ)
noncomputable def point (r : ℝ) (j : Fin (n+1)) := 1 + ((j.val:ℝ)+1)*step n r
noncomputable def radius (n : ℕ) (r : ℝ) := step n r / 3

lemma step_pos (hr : 1 < r) (n : ℕ) : 0 < step n r :=
  div_pos (by nlinarith) (by positivity)

lemma inside (hr : 1 < r) (j : Fin (n+1)) :
    1 < point r j - radius n r ∧ point r j + radius n r < r^2 := by
  have p := step_pos hr n
  have e : ((n:ℝ)+2)*step n r = r^2-1 := by
    unfold step; field_simp
  have u : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold point radius
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j.val]

lemma apart (hr : 1 < r) {i j : Fin (n+1)} (h : i < j) :
    point r i + radius n r < point r j - radius n r := by
  have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold point radius
  nlinarith [step_pos hr n]

/-- The cut at `a` finds the only possible index of a wall inside one period. -/
lemma wall_index (hq : Base Q) {sd : SpectralData Q} {k : Fin n → ℤ}
    (hk : Cut sd a (fun _ => False) k) (z : ℤ × Fin n)
    (lo : a < tu sd z) (hi : tu sd z < a * sd.ρ^2) : z.1 = k z.2 + 1 := by
  have m : ¬z.1 ≤ k z.2 := fun e => (not_lt.mpr lo.le) (((hk z).mp e).resolve_right (·.2))
  have q := tu_succ hq.sk hq.up sd (z.1-1) z.2
  rw [sub_add_cancel, show (z.1,z.2) = z from rfl] at q
  rw [q,mul_comm a] at hi
  have lt := lt_of_mul_lt_mul_left hi (sq_nonneg _)
  have : z.1 - 1 ≤ k z.2 := (hk _).mpr (.inl lt)
  omega

/-- At least one closed interval misses every wall even after an arbitrary
unknown positive scaling `a` of the whole pencil. -/
theorem grid_gap (hq : Base Q) (sd : SpectralData Q) (ha : 0 < a) :
    ∃ j : Fin (n+1), ∀ z, tu sd z < a * (point sd.ρ j - radius n sd.ρ) ∨
                          a * (point sd.ρ j + radius n sd.ρ) < tu sd z := by
  obtain ⟨k,hk⟩ := cut0 hq sd ha
  by_contra! bad
  choose z lo hi using bad
  have hz (i : Fin (n+1)) : (z i).1 = k (z i).2 + 1 := by
    obtain ⟨l,u⟩ := inside sd.one_lt i
    apply wall_index hq hk
    · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left l ha) (lo i)
    · exact (hi i).trans_lt (mul_lt_mul_of_pos_left u ha)
  have inc {i j : Fin (n+1)} (ij : i < j) : (z i).2 ≠ (z j).2 := by
    intro h
    have e : z i = z j := Prod.ext (by rw [hz,hz,h]) h
    have := (hi i).trans_lt ((mul_lt_mul_of_pos_left (apart sd.one_lt ij) ha).trans_le (lo j))
    exact (lt_irrefl _ : ¬tu sd (z j) < _) (e ▸ this)
  have inj : Function.Injective (fun i => (z i).2) := by
    intro i j h; rcases lt_trichotomy i j with lt|eq|gt
    · exact (inc lt h).elim
    · exact eq
    · exact (inc gt h.symm).elim
  have := Fintype.card_le_of_injective _ inj
  simp at this

/-- One and the same Euler-dual section throughout an interval. -/
theorem shared_cut (hq : Base Q) (sd : SpectralData Q) (ha : 0 < a) :
    ∃ (j : Fin (n+1)) (k : Fin n → ℤ), ∀ t : ℝ, point sd.ρ j - radius n sd.ρ ≤ t →
      t ≤ point sd.ρ j + radius n sd.ρ → Cut sd (a*t) (fun _ => False) k := by
  obtain ⟨j,good⟩ := grid_gap hq sd ha
  have l := (inside sd.one_lt j).1
  obtain ⟨k,hk⟩ := cut0 hq sd (mul_pos ha (lt_trans zero_lt_one l))
  refine ⟨j,k, fun t ht hu z => ?_⟩
  simp only [hk z, and_false, or_false]
  exact ⟨fun e => e.trans_le (mul_le_mul_of_nonneg_left ht ha.le),fun e =>
    (good z).resolve_right fun v => not_lt.mpr (mul_le_mul_of_nonneg_left hu ha.le) (v.trans e)⟩
end QuiverMutation.TwoPages
