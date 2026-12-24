import QuiverMutation.SimpleDesc.EvictBitsLam

/-!
# LEVICT bit sizes: rationals with a known denominator (for the step-5 oracle, `LEVICT-PROOF.md` §8.2)

`LEVICT-PROOF.md` §8.2: "the coordinate data have denominators dividing `rL` or `2L`". `DenB x D M`: `D > 0` and
`D·x` is an integer of absolute value `≤ M`; then `den x ≤ D`, `|num x| ≤ M` and `|x| ≤ M` (`DenB.bits`). Closure
under the operations of the coordinate procedures: integers, `+`, `−`, `·`, division by a nonzero integer, finite
sums with a common denominator, `⌊·⌋`, `round`, `x − ⌊x⌋`, `|·|`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset

/-- `x` has denominator dividing `D > 0` and `|D·x| ≤ M`. -/
def DenB (x : ℚ) (D M : ℤ) : Prop := 0 < D ∧ ∃ z : ℤ, (z : ℚ) = D * x ∧ |z| ≤ M

namespace DenB

variable {x y : ℚ} {D E M M' : ℤ}

lemma bits (h : DenB x D M) : (x.den : ℤ) ≤ D ∧ |x.num| ≤ M ∧ |x| ≤ M := by
  obtain ⟨hD, z, hz, hzM⟩ := h
  obtain ⟨h1, h2⟩ := Phase.rat_den_num_le hD.ne' hz
  refine ⟨by rwa [abs_of_pos hD] at h1, le_trans h2 hzM, ?_⟩
  have hD1 : (1 : ℚ) ≤ D := by exact_mod_cast hD
  have e : |(z : ℚ)| = (D : ℚ) * |x| := by rw [hz, abs_mul, abs_of_pos (by linarith)]
  have hzq : |(z : ℚ)| ≤ M := by rw [← Int.cast_abs]; exact_mod_cast hzM
  nlinarith [abs_nonneg x]

lemma nonneg (h : DenB x D M) : 0 ≤ M := by
  obtain ⟨-, z, -, hz⟩ := h; exact le_trans (abs_nonneg z) hz

lemma mono (h : DenB x D M) (hM : M ≤ M') : DenB x D M' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, le_trans h.2.choose_spec.2 hM⟩

lemma int (k : ℤ) {M : ℤ} (hk : |k| ≤ M) : DenB (k : ℚ) 1 M := ⟨one_pos, k, by simp, hk⟩

lemma scale (h : DenB x D M) (hE : 0 < E) : DenB x (D * E) (M * E) := by
  obtain ⟨hD, z, hz, hzM⟩ := h
  refine ⟨mul_pos hD hE, z * E, by push_cast; rw [hz]; ring, ?_⟩
  rw [abs_mul, abs_of_pos hE]; exact mul_le_mul_of_nonneg_right hzM hE.le

lemma add (h1 : DenB x D M) (h2 : DenB y D M') : DenB (x + y) D (M + M') := by
  obtain ⟨hD, z, hz, hzM⟩ := h1
  obtain ⟨-, z', hz', hzM'⟩ := h2
  exact ⟨hD, z + z', by push_cast; rw [hz, hz']; ring, le_trans (abs_add_le _ _) (add_le_add hzM hzM')⟩

lemma neg (h : DenB x D M) : DenB (-x) D M := by
  obtain ⟨hD, z, hz, hzM⟩ := h
  exact ⟨hD, -z, by push_cast; rw [hz]; ring, by rw [abs_neg]; exact hzM⟩

lemma sub (h1 : DenB x D M) (h2 : DenB y D M') : DenB (x - y) D (M + M') := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

lemma mul (h1 : DenB x D M) (h2 : DenB y E M') : DenB (x * y) (D * E) (M * M') := by
  obtain ⟨hD, z, hz, hzM⟩ := h1
  obtain ⟨hE, z', hz', hzM'⟩ := h2
  refine ⟨mul_pos hD hE, z * z', by push_cast; rw [hz, hz']; ring, ?_⟩
  rw [abs_mul]; exact mul_le_mul hzM hzM' (abs_nonneg _) (le_trans (abs_nonneg _) hzM)

lemma div_int (h : DenB x D M) {L : ℤ} (hL : L ≠ 0) : DenB (x / L) (D * |L|) M := by
  obtain ⟨hD, z, hz, hzM⟩ := h
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL
  refine ⟨mul_pos hD (abs_pos.2 hL), z * SignType.sign L, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hL with hl | hl
    · have : (SignType.sign L : ℤ) = -1 := by simp [hl]
      rw [this, abs_of_neg hl]; push_cast; rw [hz]; field_simp
    · have : (SignType.sign L : ℤ) = 1 := by simp [hl]
      rw [this, abs_of_pos hl]; push_cast; rw [hz]; field_simp
  · rw [abs_mul]
    rcases lt_or_gt_of_ne hL with hl | hl
    · have : (SignType.sign L : ℤ) = -1 := by simp [hl]
      rw [this]; simpa using hzM
    · have : (SignType.sign L : ℤ) = 1 := by simp [hl]
      rw [this]; simpa using hzM

lemma abs (h : DenB x D M) : DenB |x| D M := by
  obtain ⟨hD, z, hz, hzM⟩ := h
  refine ⟨hD, |z|, ?_, by rw [abs_abs]; exact hzM⟩
  push_cast; rw [hz, abs_mul, abs_of_pos (by exact_mod_cast hD : (0 : ℚ) < D)]

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ℤ} (hf : ∀ i ∈ s, DenB (f i) D (g i)) (hD : 0 < D) :
    DenB (∑ i ∈ s, f i) D (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hD, 0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma sum_const {ι : Type*} (s : Finset ι) {f : ι → ℚ} (hf : ∀ i ∈ s, DenB (f i) D M) (hD : 0 < D) :
    DenB (∑ i ∈ s, f i) D (s.card * M) := by
  have := sum s hf hD
  simpa using this

/-- Integer parts: `|⌊x⌋| ≤ M + 1`. -/
lemma floor_le (h : DenB x D M) : |⌊x⌋| ≤ M + 1 := by
  obtain ⟨-, -, hx⟩ := h.bits
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  obtain ⟨a1, a2⟩ := abs_le.1 hx
  have hM : ((M : ℤ) : ℚ) = (M : ℚ) := rfl
  rw [abs_le]; constructor
  · have : (-(M : ℚ) - 1 : ℚ) < ⌊x⌋ := by linarith
    have : -M - 1 < ⌊x⌋ := by exact_mod_cast this
    omega
  · have : ((⌊x⌋ : ℤ) : ℚ) ≤ M := by linarith
    have : ⌊x⌋ ≤ M := by exact_mod_cast this
    omega

lemma floor (h : DenB x D M) : DenB (⌊x⌋ : ℚ) 1 (M + 1) := int _ h.floor_le

/-- Nearest integers: `|round x| ≤ M + 1`. -/
lemma round_le (h : DenB x D M) : |round x| ≤ M + 1 := by
  obtain ⟨-, -, hx⟩ := h.bits
  have h1 := abs_sub_round x
  obtain ⟨a1, a2⟩ := abs_le.1 hx
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  rw [abs_le]; constructor
  · have : (-(M : ℚ) - 1 : ℚ) ≤ round x := by linarith
    have : -M - 1 ≤ round x := by exact_mod_cast this
    omega
  · have : ((round x : ℤ) : ℚ) ≤ M + 1 := by linarith
    exact_mod_cast this

lemma round (h : DenB x D M) : DenB (round x : ℚ) 1 (M + 1) := int _ h.round_le

/-- Fractional parts `x − ⌊x⌋`. -/
lemma frac (h : DenB x D M) : DenB (x - ⌊x⌋) D (M + (M + 1) * D) := by
  have h2 := (h.floor.scale h.1)
  rw [one_mul] at h2
  exact h.sub h2

/-- Residuals `x − round x`. -/
lemma rres (h : DenB x D M) : DenB (x - _root_.round x) D (M + (M + 1) * D) := by
  have h2 := (h.round.scale h.1)
  rw [one_mul] at h2
  exact h.sub h2

end DenB

end QuiverMutation.SimpleDesc.Evict
