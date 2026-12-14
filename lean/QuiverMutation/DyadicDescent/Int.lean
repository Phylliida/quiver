import QuiverMutation.DyadicDescent.Spec
import Mathlib.Data.Nat.Size

/-!
# Integer facts about one crossing (`DESCENT-PROOF.md` Lemma 2.1)

For heights `0 ≤ e < a < b`, `0 ≤ f`, contact `c > 0` with the integer gap `c a b < a² + b²` (the checks of
`shorter`), and the coefficients `crossCoeffs a b c = (p, q, r, s, contact)` with both new heights above
their new error bounds (no `MorePrecision`):

* `cross_le`: the new heights satisfy `p a + q b ≤ a` and `r a + s b < b`;
* `cross_noloss`: if no bit is lost, the step is ordinary with `η = +1`:
  `(p, q, r, s, contact) = (1, 0, -c, 1, -c)`, and `bitLen a < bitLen b`.

Also `bitLen_mono`, `bitLen_lt_of_two_mul_le`, `bitLen_pos`.
-/

namespace QuiverMutation.DyadicDescent

/-! ### Bit lengths -/

lemma bitLen_mono {u v : ℤ} (hu : 0 ≤ u) (huv : u ≤ v) : bitLen u ≤ bitLen v := by
  unfold bitLen
  exact Nat.size_le_size (by omega)

lemma bitLen_lt_of_two_mul_le {u v : ℤ} (hu : 0 < u) (huv : 2 * u ≤ v) : bitLen u < bitLen v := by
  unfold bitLen
  rw [Nat.lt_size]
  have h1 : u.natAbs < 2 ^ Nat.size u.natAbs := Nat.lt_size_self _
  have h2 : 0 < Nat.size u.natAbs := Nat.size_pos.2 (by omega)
  have h3 : 2 ^ (Nat.size u.natAbs - 1) ≤ u.natAbs := Nat.lt_size.1 (by omega)
  have h4 : 2 ^ Nat.size u.natAbs = 2 * 2 ^ (Nat.size u.natAbs - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

lemma bitLen_pos {u : ℤ} (hu : 0 < u) : 0 < bitLen u := by
  unfold bitLen; exact Nat.size_pos.2 (by omega)

/-- `2^(bitLen u - 1) ≤ u < 2^bitLen u` for `u > 0`, as integers. -/
lemma bitLen_bounds {u : ℤ} (hu : 0 < u) :
    (2 : ℤ) ^ (bitLen u - 1) ≤ u ∧ u < 2 ^ bitLen u := by
  unfold bitLen
  have h1 : u.natAbs < 2 ^ Nat.size u.natAbs := Nat.lt_size_self _
  have h2 : 0 < Nat.size u.natAbs := Nat.size_pos.2 (by omega)
  have h3 : 2 ^ (Nat.size u.natAbs - 1) ≤ u.natAbs := Nat.lt_size.1 (by omega)
  constructor
  · have := (Nat.cast_le (α := ℤ)).2 h3
    push_cast at this; rwa [abs_of_pos hu] at this
  · have := (Nat.cast_lt (α := ℤ)).2 h1
    push_cast at this; rwa [abs_of_pos hu] at this

/-! ### The crossing table -/

section Cross

variable {a b c e f p q r s ct : ℤ}

lemma crossCoeffs_div (h : c = 2 ∧ b < 2 * a) :
    crossCoeffs a b c = (a / (b - a) + 1, -(a / (b - a)), -(a / (b - a)) - 2, a / (b - a) + 1, -2) := by
  simp [crossCoeffs, h]

lemma crossCoeffs_ord (h : ¬ (c = 2 ∧ b < 2 * a)) :
    crossCoeffs a b c = (1, 0, -(if b > c * a then 1 else -1) * c, (if b > c * a then 1 else -1),
      -(if b > c * a then 1 else -1) * c) := by
  rw [crossCoeffs, if_neg h]

/-- In the division case the new heights are `a mod (b - a)` and `(b - a) - a mod (b - a)`. -/
lemma div_heights (hab : a < b) (k : ℤ) (hk : k = a / (b - a)) :
    (k + 1) * a + -k * b = a % (b - a) ∧ (-k - 2) * a + (k + 1) * b = (b - a) - a % (b - a) := by
  have h := Int.ediv_add_emod a (b - a)
  rw [← hk] at h
  constructor <;> nlinarith

variable (he : 0 ≤ e) (hf : 0 ≤ f) (hab : a < b) (ha : e < a) (hc : 0 < c)
  (hgap : c * a * b < a * a + b * b) (hco : crossCoeffs a b c = (p, q, r, s, ct))
  (hx : |p| * e + |q| * f < p * a + q * b) (hy : |r| * e + |s| * f < r * a + s * b)
include he hf hab ha hc hgap hco hx hy

/-- **Lemma 2.1, heights**: `a' ≤ a` and `b' < b`; moreover the taller loses a bit unless the step is an
ordinary `η = +1` step. -/
theorem cross_table :
    p * a + q * b ≤ a ∧ r * a + s * b < b ∧
      (¬ (c = 2 ∧ b < 2 * a) ∧ b > c * a ∨ bitLen (r * a + s * b) < bitLen b) := by
  have hpe : 0 ≤ |p| * e + |q| * f := by positivity
  have hre : 0 ≤ |r| * e + |s| * f := by positivity
  by_cases hd : c = 2 ∧ b < 2 * a
  · rw [crossCoeffs_div hd] at hco
    simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    obtain ⟨h1, h2⟩ := div_heights hab (a / (b - a)) rfl
    have hm0 : 0 ≤ a % (b - a) := Int.emod_nonneg _ (by omega)
    have hm1 : a % (b - a) < b - a := Int.emod_lt_of_pos _ (by omega)
    rw [h1, h2] at *
    refine ⟨by omega, by omega, Or.inr (bitLen_lt_of_two_mul_le (by omega) (by omega))⟩
  · rw [crossCoeffs_ord hd] at hco
    simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    by_cases hη : b > c * a
    · simp only [if_pos hη] at hx hy ⊢
      have hca := mul_pos hc (show 0 < a by omega)
      refine ⟨by linarith, by linarith [show -(1:ℤ) * c * a + 1 * b = b - c * a by ring], Or.inl ⟨hd, hη⟩⟩
    · simp only [if_neg hη] at hx hy ⊢
      have hy' : 0 < c * a - b := by simp at hy; nlinarith [mul_nonneg (abs_nonneg c) he]
      -- `c ≥ 3` and `b > 2a`
      have hc3 : 3 ≤ c := by
        by_contra h3
        have : c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl
        · nlinarith
        · exact hd ⟨rfl, by omega⟩
      have h2a : 2 * a < b := by
        by_contra h2
        nlinarith [mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ c from hc3) (show 0 ≤ a * b by nlinarith)]
      have hyb : (c * a - b) * b < a * a := by nlinarith
      have hya : 2 * (c * a - b) < a := by nlinarith
      have e1 : -(-1 : ℤ) * c * a + -1 * b = c * a - b := by ring
      have e2 : (1 : ℤ) * a + 0 * b = a := by ring
      rw [e1, e2]
      exact ⟨le_refl a, by omega, Or.inr (bitLen_lt_of_two_mul_le hy' (by omega))⟩

/-- **Lemma 2.1(3,4)**: a crossing without bit loss is an ordinary `η = +1` step, with
`bitLen a < bitLen b`. -/
theorem cross_noloss (hno : ¬ (bitLen (p * a + q * b) < bitLen a ∨ bitLen (r * a + s * b) < bitLen b)) :
    p = 1 ∧ q = 0 ∧ r = -c ∧ s = 1 ∧ ct = -c ∧ bitLen a < bitLen b := by
  obtain ⟨-, -, h⟩ := cross_table he hf hab ha hc hgap hco hx hy
  rcases h with ⟨hd, hη⟩ | h
  · rw [crossCoeffs_ord hd] at hco
    simp only [Prod.mk.injEq, if_pos hη] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    refine ⟨rfl, rfl, by ring, rfl, by ring, ?_⟩
    push Not at hno
    obtain ⟨-, hb⟩ := hno
    have e1 : -(1 : ℤ) * c * a + 1 * b = b - c * a := by ring
    rw [e1] at hb hy
    simp at hy
    have hpos : 0 < b - c * a := by linarith
    obtain ⟨hb1, -⟩ := bitLen_bounds hpos
    obtain ⟨-, hb2⟩ := bitLen_bounds (show 0 < b by omega)
    have hbb : (2 : ℤ) ^ (bitLen b - 1) ≤ 2 ^ (bitLen (b - c * a) - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hbpos := bitLen_pos (show 0 < b by omega)
    have hsplit : (2 : ℤ) ^ bitLen b = 2 * 2 ^ (bitLen b - 1) := by
      rw [← pow_succ']; congr 1; omega
    -- `c a < 2^(k-1)`, so `a < 2^(k-1)`
    have hca : c * a < 2 ^ (bitLen b - 1) := by linarith
    have ha' : a < 2 ^ (bitLen b - 1) := by nlinarith
    unfold bitLen at ha' hbpos ⊢
    have := Nat.size_le.2 (show a.natAbs < 2 ^ (Nat.size b.natAbs - 1) by
      have h' : ((a.natAbs : ℤ)) < ((2 ^ (Nat.size b.natAbs - 1) : ℕ) : ℤ) := by
        push_cast; rw [abs_of_pos (by omega)]; exact ha'
      exact_mod_cast h')
    omega
  · exact absurd (Or.inr h) hno

end Cross

end QuiverMutation.DyadicDescent
