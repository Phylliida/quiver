import QuiverMutation.Affine.Solve
import QuiverMutation.E2E.Strategy

/-!
# E2E (A), task 2: coordinate caps for vectors in a chamber cone

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, item 2 (V12 §6.18 "(Bits)"). Let `π_k = P e_k` be the simple roots of the
target chamber (written in the coordinates of the run, e.g. the input frame), with heights `φ(π_k) ≥ h_min > 0`,
and let each signed coordinate vector `s_a e_a` be a nonnegative integer combination `Σ_k M_{ak} π_k` of height
`≤ H₀` (the start state `normPos ψ ∘ e` is in the chamber cone). Then every nonnegative integer combination `x` of
the `π_k` of height `≤ H` has coordinates

  `|x_a| ≤ n! · B^n`, for any natural `B` with `H₀ ≤ h_min B` and `H ≤ h_min B`.

With `B = ⌈H₀ / h_min⌉ ≤ 2^X` this is `n! · 2^{nX}` (V12: `(n-1)! · 2^{nX}`, by a sharper cofactor count).

Proof: `P Mᵀ = diag(s)` so `(Mᵀ diag s) P = 1`; hence `Mᵀ (s ⊙ x) = c` for `x = P c`: an integer system with
entries `M_{ak} ≤ H₀/h_min` and right-hand side `c_k ≤ H/h_min` (`φ(x) = Σ c_k φ(π_k) ≥ h_min Σ c_k`), solved by
Cramer's rule (`Affine.cramer_bound`).

Main results: `coord_bound` (integer form), **`cone_coord_bound`** (the cap), `tuple_coord_bound` (every vector
of a tuple).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma mul_transpose_eq_diagonal {P M : Mat n} {s : Fin n → ℤ}
    (hcol : ∀ a, P *ᵥ (fun k => M a k) = s a • simple a) : P * Mᵀ = diagonal s := by
  ext i a
  have := congr_fun (hcol a) i
  simp only [mulVec, dotProduct, Pi.smul_apply, simple, smul_eq_mul] at this
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [transpose_apply]
  rw [this]
  by_cases h : i = a
  · subst h; simp
  · simp [h]

/-- **The integer form**: if `P Mᵀ = diag(s)` with signs `s`, then `x = P c` has `|x_a| ≤ n! B^n` whenever the
entries of `M` and of `c` are at most `B`. -/
theorem coord_bound {P M : Mat n} {s : Fin n → ℤ} (hs : ∀ a, s a = 1 ∨ s a = -1)
    (hcol : ∀ a, P *ᵥ (fun k => M a k) = s a • simple a) {c x : Vec n} (hx : x = P *ᵥ c) {B : ℕ}
    (hM : ∀ a k, |M a k| ≤ B) (hc : ∀ k, |c k| ≤ B) (a : Fin n) : |x a| ≤ (n.factorial * B ^ n : ℕ) := by
  have hPM := mul_transpose_eq_diagonal hcol
  have hss : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    rw [diagonal_apply, one_apply]
    split_ifs with h
    · rcases hs i with h' | h' <;> rw [h'] <;> norm_num
    · rfl
  have hQP : (Mᵀ * diagonal s) * P = 1 := by
    rw [mul_eq_one_comm, ← Matrix.mul_assoc, hPM, hss]
  -- the system `Mᵀ z = c` with `z = s ⊙ x`
  set z : Vec n := diagonal s *ᵥ x with hz
  have hsys : Mᵀ *ᵥ z = c := by
    rw [hz, mulVec_mulVec, hx, mulVec_mulVec, hQP, one_mulVec]
  have hR : Mᵀ * (diagonal s * P) = 1 := by rw [← Matrix.mul_assoc]; exact hQP
  have hR' : (diagonal s * P) * Mᵀ = 1 := mul_eq_one_comm.1 hR
  -- injectivity over `ℚ`
  have hinj : Affine.Inj fun i j => ((Mᵀ i j : ℤ) : ℚ) := by
    intro v hv
    have hR'q : ((Int.castRingHom ℚ).mapMatrix (diagonal s * P)) * ((Int.castRingHom ℚ).mapMatrix Mᵀ) = 1 := by
      rw [← map_mul, hR', map_one]
    have hMv : ((Int.castRingHom ℚ).mapMatrix Mᵀ) *ᵥ v = 0 := by
      funext i; simpa [RingHom.mapMatrix_apply, mulVec, dotProduct] using hv i
    have := congrArg (fun u => ((Int.castRingHom ℚ).mapMatrix (diagonal s * P)) *ᵥ u) hMv
    simp only [mulVec_mulVec, hR'q, one_mulVec, mulVec_zero] at this
    exact this
  have hsol : ∀ i, ∑ j, ((Mᵀ i j : ℤ) : ℚ) * (z j : ℚ) = (c i : ℚ) := by
    intro i
    have := congr_fun hsys i
    simp only [mulVec, dotProduct] at this
    exact_mod_cast this
  have hb := Affine.cramer_bound Mᵀ hinj c hsol (fun i j => by rw [transpose_apply]; exact hM j i) hc a
  have hza : z a = s a * x a := by
    rw [hz, mulVec_diagonal]
  have : |(z a : ℚ)| = |(x a : ℚ)| := by
    rw [hza]; push_cast
    rcases hs a with h | h <;> rw [h] <;> simp
  rw [this] at hb
  exact_mod_cast hb

/-- **The coordinate cap for the chamber cone.** -/
theorem cone_coord_bound {P M : Mat n} {s : Fin n → ℤ} (hs : ∀ a, s a = 1 ∨ s a = -1)
    (hcol : ∀ a, P *ᵥ (fun k => M a k) = s a • simple a) (hM0 : ∀ a k, 0 ≤ M a k)
    {φ : Fin n → ℝ} {hmin H0 H : ℝ} (hm : 0 < hmin) (hπ : ∀ k, hmin ≤ ev φ (P *ᵥ simple k))
    (hH0 : ∀ a, ev φ (s a • simple a) ≤ H0) {c x : Vec n} (hc0 : ∀ k, 0 ≤ c k) (hx : x = P *ᵥ c)
    (hH : ev φ x ≤ H) {B : ℕ} (hB0 : H0 ≤ hmin * B) (hB : H ≤ hmin * B) (a : Fin n) :
    |x a| ≤ (n.factorial * B ^ n : ℕ) := by
  -- heights of nonnegative combinations
  have hev : ∀ v : Vec n, ev φ (P *ᵥ v) = ∑ k, (v k : ℝ) * ev φ (P *ᵥ simple k) := by
    intro v
    have hcolk : ∀ k, P *ᵥ simple k = fun i => P i k := by
      intro k; funext i; simp [simple, mulVec, dotProduct, Pi.single_apply]
    simp only [hcolk]
    simp only [ev, mulVec, dotProduct]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hcoef : ∀ (v : Vec n) (K : ℝ), (∀ k, 0 ≤ v k) → ev φ (P *ᵥ v) ≤ K → ∀ k, (v k : ℝ) * hmin ≤ K := by
    intro v K hv hK k
    rw [hev] at hK
    have hle : (v k : ℝ) * ev φ (P *ᵥ simple k) ≤ ∑ j, (v j : ℝ) * ev φ (P *ᵥ simple j) :=
      Finset.single_le_sum (f := fun j => (v j : ℝ) * ev φ (P *ᵥ simple j))
        (fun j _ => mul_nonneg (by exact_mod_cast hv j) (le_trans hm.le (hπ j))) (Finset.mem_univ k)
    have : (v k : ℝ) * hmin ≤ (v k : ℝ) * ev φ (P *ᵥ simple k) :=
      mul_le_mul_of_nonneg_left (hπ k) (by exact_mod_cast hv k)
    linarith
  have hBM : ∀ a k, |M a k| ≤ B := by
    intro a k
    have h1 := hcoef (fun k => M a k) H0 (hM0 a) (by rw [hcol a]; exact hH0 a) k
    rw [abs_of_nonneg (hM0 a k)]
    have : (M a k : ℝ) ≤ B := by
      by_contra hc; push Not at hc
      have : hmin * B < (M a k : ℝ) * hmin := by nlinarith
      linarith
    exact_mod_cast this
  have hBc : ∀ k, |c k| ≤ B := by
    intro k
    have h1 := hcoef c H hc0 (by rw [← hx]; exact hH) k
    rw [abs_of_nonneg (hc0 k)]
    have : (c k : ℝ) ≤ B := by
      by_contra hc; push Not at hc
      have : hmin * B < (c k : ℝ) * hmin := by nlinarith
      linarith
    exact_mod_cast this
  exact coord_bound hs hcol hx hBM hBc a

/-- **Every vector of a tuple in the chamber cone** with heights `≤ H₀` has coordinates `≤ n! B^n`. -/
theorem tuple_coord_bound {P M : Mat n} {s : Fin n → ℤ} (hs : ∀ a, s a = 1 ∨ s a = -1)
    (hcol : ∀ a, P *ᵥ (fun k => M a k) = s a • simple a) (hM0 : ∀ a k, 0 ≤ M a k)
    {φ : Fin n → ℝ} {hmin H0 : ℝ} (hm : 0 < hmin) (hπ : ∀ k, hmin ≤ ev φ (P *ᵥ simple k))
    (hH0 : ∀ a, ev φ (s a • simple a) ≤ H0) {Γ : Fin n → Vec n}
    (hcone : ∀ i, ∃ c : Vec n, (∀ k, 0 ≤ c k) ∧ Γ i = P *ᵥ c) (hΓ : ∀ i, ev φ (Γ i) ≤ H0)
    {B : ℕ} (hB0 : H0 ≤ hmin * B) (i a : Fin n) : |Γ i a| ≤ (n.factorial * B ^ n : ℕ) := by
  obtain ⟨c, hc0, hx⟩ := hcone i
  exact cone_coord_bound hs hcol hM0 hm hπ hH0 hc0 hx (hΓ i) hB0 hB0 a

end QuiverMutation.E2E.A
