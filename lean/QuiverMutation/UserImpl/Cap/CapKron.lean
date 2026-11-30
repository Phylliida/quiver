import QuiverMutation.Liouville
import QuiverMutation.UserImpl.Cap.CapCoords

/-!
# Liouville in `ℚ(ρ, 2^{1/(m+1)})` via a Kronecker matrix (CAP-LEAN-BLUEPRINT M8.1)

For an integer matrix `c` with a real eigenvalue `ρ`, integer polynomials `F, G` and `t` with `t^{m+1} = 2`, the
number `ζ = t F(ρ) + G(ρ)` is an eigenvalue of the integer matrix `N = C ⊗ F(c) + 1 ⊗ G(c)` of size `(m+1)n`, where
`C` is the `2`-weighted cyclic shift (`C^{m+1} = 2`, `cyc_pow`), with eigenvector `w ⊗ y`, `w_i = t^i`. Every
eigenvalue `z` of `N` has the form `ω F(l) + G(l)` with `ω^{m+1} = 2` and `l` an eigenvalue of `c`: with
`K = C ⊗ F(c)` and `D = z − 1 ⊗ G(c)`, `K^{m+1} v = D^{m+1} v`, so `1 ⊗ h_z(c)` is singular for
`h_z = (z − G)^{m+1} − 2F^{m+1}`, hence `h_z(c)` is, and spectral mapping gives `l`. Liouville (`liouville_of_root`)
on the characteristic polynomial of `N` gives `kron_liouville`.
-/

namespace QuiverMutation

open Matrix Polynomial

open scoped Kronecker

variable {n : ℕ}

namespace Kron

/-- The `2`-weighted cyclic shift of size `m + 1`. -/
def cyc (R : Type*) [CommRing R] (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun i j =>
  if j.val = i.val + 1 then 1 else if i.val = m ∧ j.val = 0 then 2 else 0

variable {R : Type*} [CommRing R]

/-- The action of the shift on vectors. -/
lemma cyc_mulVec (m : ℕ) (x : Fin (m + 1) → R) (i : Fin (m + 1)) :
    (cyc R m *ᵥ x) i = if h : i.val + 1 ≤ m then x ⟨i.val + 1, by omega⟩ else 2 * x 0 := by
  simp only [mulVec, dotProduct, cyc]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun e => hb (Fin.ext (by simpa using e))), if_neg (by omega), zero_mul]
    · simp
  · have hm : i.val = m := by have := i.isLt; omega
    rw [Finset.sum_eq_single 0]
    · rw [if_neg (by simp), if_pos ⟨hm, rfl⟩]
    · intro b _ hb
      rw [if_neg (by have := b.isLt; omega), if_neg (fun e => hb (Fin.ext e.2)), zero_mul]
    · simp

/-- Powers of the shift on vectors. -/
lemma cyc_pow_mulVec (m : ℕ) (x : Fin (m + 1) → R) :
    ∀ (k : ℕ) (_hk : k ≤ m + 1) (i : Fin (m + 1)), (cyc R m ^ k *ᵥ x) i =
      if h : i.val + k ≤ m then x ⟨i.val + k, by omega⟩
      else 2 * x ⟨i.val + k - (m + 1), by have := i.isLt; omega⟩ := by
  intro k
  induction k with
  | zero => intro _ i; rw [pow_zero, one_mulVec, dif_pos (by omega)]; simp
  | succ k ih =>
    intro hk i
    rw [pow_succ', ← mulVec_mulVec, cyc_mulVec]
    by_cases h1 : i.val + 1 ≤ m
    · rw [dif_pos h1, ih (by omega)]
      by_cases h2 : i.val + 1 + k ≤ m
      · rw [dif_pos (show (⟨i.val + 1, by omega⟩ : Fin (m + 1)).val + k ≤ m from h2),
          dif_pos (show i.val + (k + 1) ≤ m by omega)]
        congr 1; ext; simp; have := i.isLt; omega
      · rw [dif_neg (show ¬ (⟨i.val + 1, by omega⟩ : Fin (m + 1)).val + k ≤ m from h2),
          dif_neg (show ¬ i.val + (k + 1) ≤ m by omega)]
        congr 2; ext; simp; have := i.isLt; omega
    · rw [dif_neg h1, ih (by omega), dif_pos (show (0 : Fin (m + 1)).val + k ≤ m by simp; omega),
        dif_neg (show ¬ i.val + (k + 1) ≤ m by omega)]
      congr 2; ext; simp; have := i.isLt; omega

/-- **`C^{m+1} = 2`.** -/
lemma cyc_pow (m : ℕ) : cyc R m ^ (m + 1) = (2 : R) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  ext i j
  have h := cyc_pow_mulVec m (Pi.single j (1 : R)) (m + 1) le_rfl i
  rw [dif_neg (by omega)] at h
  have hcol : (cyc R m ^ (m + 1) *ᵥ Pi.single j 1) i = (cyc R m ^ (m + 1)) i j := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol] at h
  rw [h, show (⟨i.val + (m + 1) - (m + 1), by omega⟩ : Fin (m + 1)) = i from Fin.ext (by simp)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `aeval` of a matrix on an eigenvector. -/
lemma aeval_mulVec_eig {k : ℕ} (M : Matrix (Fin k) (Fin k) R) {v : Fin k → R}
    {μ : R} (hv : M *ᵥ v = μ • v) (p : ℤ[X]) : aeval M p *ᵥ v = aeval μ p • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  | monomial j a =>
    have hpow : ∀ j : ℕ, (M ^ j) *ᵥ v = μ ^ j • v := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ', mul_comm]
    rw [aeval_monomial, aeval_monomial, ← mulVec_mulVec, hpow, mulVec_smul]
    ext i
    simp
    ring

/-- The Kronecker product on pure tensors. -/
lemma kron_mulVec_tensor {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (B : Matrix (Fin b) (Fin b) R) (w : Fin a → R) (y : Fin b → R) :
    (A ⊗ₖ B) *ᵥ (fun p => w p.1 * y p.2) = fun p => (A *ᵥ w) p.1 * (B *ᵥ y) p.2 := by
  ext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma kron_sub {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B C : Matrix (Fin b) (Fin b) R) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext p q; simp [kroneckerMap_apply, mul_sub]

lemma kron_pow {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    ∀ k : ℕ, (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k)
  | 0 => by simp
  | k + 1 => by rw [pow_succ, kron_pow A B k, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

end Kron

open Kron

/-- **The Kronecker–Liouville lemma** (CAP-LEAN-BLUEPRINT M8.1). -/
theorem kron_liouville (c : Mat n) (F G : ℤ[X]) (m : ℕ) {ρ t : ℝ}
    (hρ : (c.charpoly.map (algebraMap ℤ ℝ)).IsRoot ρ) (ht : t ^ (m + 1) = 2)
    (h0 : t * eval ρ (F.map (algebraMap ℤ ℝ)) + eval ρ (G.map (algebraMap ℤ ℝ)) ≠ 0) {X : ℝ}
    (hX1 : 1 ≤ X) (hX : ∀ l ω : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ω ^ (m + 1) = 2 →
      ‖ω * eval l (F.map (algebraMap ℤ ℂ)) + eval l (G.map (algebraMap ℤ ℂ))‖ ≤ X) :
    1 ≤ |t * eval ρ (F.map (algebraMap ℤ ℝ)) + eval ρ (G.map (algebraMap ℤ ℝ))| *
      X ^ (n * (m + 1) - 1) := by
  classical
  set ζ := t * eval ρ (F.map (algebraMap ℤ ℝ)) + eval ρ (G.map (algebraMap ℤ ℝ)) with hζ
  set cC : Matrix (Fin n) (Fin n) ℂ := c.map (algebraMap ℤ ℂ) with hcC
  set Fc : Matrix (Fin n) (Fin n) ℂ := aeval cC F
  set Gc : Matrix (Fin n) (Fin n) ℂ := aeval cC G
  set NC : Matrix (Fin (m + 1) × Fin n) (Fin (m + 1) × Fin n) ℂ := cyc ℂ m ⊗ₖ Fc + 1 ⊗ₖ Gc with hNC
  set Nz : Matrix (Fin (m + 1) × Fin n) (Fin (m + 1) × Fin n) ℤ :=
    cyc ℤ m ⊗ₖ aeval c F + 1 ⊗ₖ aeval c G with hNz
  -- the integer matrix maps to `NC`
  have hmapA : ∀ P : ℤ[X], (aeval c P).map (algebraMap ℤ ℂ) = aeval cC P := fun P => by
    have := Polynomial.aeval_algHom_apply ((algebraMap ℤ ℂ).mapMatrix (m := Fin n)).toIntAlgHom c P
    simpa [hcC] using this.symm
  have hmapN : Nz.map (algebraMap ℤ ℂ) = NC := by
    have hA : ∀ (P : ℤ[X]) i j, algebraMap ℤ ℂ (aeval c P i j) = aeval cC P i j := fun P i j => by
      rw [← hmapA P]; rfl
    ext p q
    simp only [hNz, hNC, map_apply, add_apply, kroneckerMap_apply, map_add, map_mul, hA]
    congr 1
    · congr 1; simp only [cyc]; split_ifs <;> simp
    · congr 1; simp only [one_apply]; split_ifs <;> simp
  have hcp : Nz.charpoly.map (algebraMap ℤ ℂ) = NC.charpoly := by rw [← hmapN, Matrix.charpoly_map]
  have hcpc : c.charpoly.map (algebraMap ℤ ℂ) = cC.charpoly := by rw [hcC, Matrix.charpoly_map]
  -- `n ≥ 1`
  have hn : n ≠ 0 := by
    rintro rfl
    have : c.charpoly = 1 := Matrix.charpoly_isEmpty
    rw [this, Polynomial.map_one] at hρ
    simp at hρ
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- the eigenvector of `c` for `ρ`
  have hρC : cC.charpoly.IsRoot (ρ : ℂ) := by
    rw [← hcpc, IsRoot, eval_map, ← aeval_def, show (ρ : ℂ) = algebraMap ℝ ℂ ρ from rfl,
      aeval_algebraMap_apply, aeval_def, ← eval_map]
    rw [hρ.eq_zero, map_zero]
  obtain ⟨y, hy0, hy⟩ : ∃ y : Fin n → ℂ, y ≠ 0 ∧ cC *ᵥ y = (ρ : ℂ) • y := by
    have hdet : (scalar (Fin n) (ρ : ℂ) - cC).det = 0 := by rw [← Matrix.eval_charpoly]; exact hρC
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨y, hy0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hy
    rw [← hy]; ext i; simp [scalar_apply, mulVec_diagonal]
  have hevR : ∀ P : ℤ[X], aeval (ρ : ℂ) P = ((eval ρ (P.map (algebraMap ℤ ℝ)) : ℝ) : ℂ) := fun P => by
    rw [show (ρ : ℂ) = algebraMap ℝ ℂ ρ from rfl, aeval_algebraMap_apply, aeval_def, eval₂_eq_eval_map]
    rfl
  -- `ζ` is an eigenvalue of `NC`
  set w : Fin (m + 1) → ℂ := fun i => (t : ℂ) ^ i.val
  have hw : cyc ℂ m *ᵥ w = (t : ℂ) • w := by
    ext i
    rw [cyc_mulVec]
    split_ifs with h
    · simp [w, pow_succ, mul_comm]
    · have hi : i.val = m := by have := i.isLt; omega
      simp only [w, Pi.smul_apply, smul_eq_mul, Fin.val_zero, pow_zero, mul_one, hi]
      rw [← pow_succ', ← Complex.ofReal_pow, ht]; norm_num
  set v : Fin (m + 1) × Fin n → ℂ := fun p => w p.1 * y p.2
  have hv0 : v ≠ 0 := by
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
    intro h
    have := congrFun h (0, k)
    simp [v, w, hk] at this
  have hNv : NC *ᵥ v = (ζ : ℂ) • v := by
    rw [hNC, add_mulVec, kron_mulVec_tensor, kron_mulVec_tensor, hw, one_mulVec,
      aeval_mulVec_eig cC hy F, aeval_mulVec_eig cC hy G, hevR, hevR]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, hζ]
    push_cast; ring
  have hζroot : aeval (ζ : ℂ) Nz.charpoly = 0 := by
    have hdet : (scalar _ (ζ : ℂ) - NC).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.1
      refine ⟨v, hv0, ?_⟩
      rw [sub_mulVec, hNv]; ext p; simp [scalar_apply]
    rw [aeval_def, ← eval_map, hcp, Matrix.eval_charpoly]; exact hdet
  -- every eigenvalue of `NC` is a conjugate
  have hroots : ∀ z ∈ (Nz.charpoly.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ X := by
    intro z hz
    rw [mem_roots (Polynomial.Monic.ne_zero ((Matrix.charpoly_monic _).map _)), hcp] at hz
    have hdet : (scalar _ z - NC).det = 0 := by rw [← Matrix.eval_charpoly]; exact hz
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    set K := cyc ℂ m ⊗ₖ Fc
    set E : Matrix (Fin n) (Fin n) ℂ := scalar (Fin n) z - Gc
    set D := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ E
    have hD : D = scalar _ z - 1 ⊗ₖ Gc := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [D, E, kroneckerMap_apply, sub_apply, scalar_apply, diagonal_apply, one_apply, mul_sub]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
    have hKu : K *ᵥ u = D *ᵥ u := by
      rw [hD, sub_mulVec, eq_sub_iff_add_eq]
      rw [sub_mulVec, hNC, add_mulVec, sub_eq_zero] at hu
      exact hu.symm
    have hFG : Fc * Gc = Gc * Fc := by
      simp only [Fc, Gc, ← map_mul, mul_comm F G]
    have hcomm : Commute K D := by
      show K * D = D * K
      simp only [K, D, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      congr 1
      simp only [E, Matrix.mul_sub, Matrix.sub_mul, hFG]
      rw [scalar_commute _ (fun _ => Commute.all _ _) Fc]
    have hpowu : ∀ j : ℕ, (K ^ j) *ᵥ u = (D ^ j) *ᵥ u := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_mulVec, ((hcomm.pow_right j).eq), ← mulVec_mulVec, hKu,
          mulVec_mulVec, ← pow_succ]
    have hKpow : K ^ (m + 1) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ ((2 : ℂ) • Fc ^ (m + 1)) := by
      rw [kron_pow, cyc_pow, smul_kronecker, kronecker_smul]
    have hDpow : D ^ (m + 1) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ (E ^ (m + 1)) := by
      rw [kron_pow, one_pow]
    set h : ℂ[X] := (C z - G.map (algebraMap ℤ ℂ)) ^ (m + 1) - 2 * (F.map (algebraMap ℤ ℂ)) ^ (m + 1)
    have hH : aeval cC h = E ^ (m + 1) - (2 : ℂ) • Fc ^ (m + 1) := by
      simp only [h, E, Fc, Gc, map_sub, map_pow, map_mul, map_ofNat, aeval_C, aeval_map_algebraMap]
      congr 1
      all_goals first
        | rw [two_mul, two_smul]
        | (congr 2; ext i j; simp [Matrix.algebraMap_eq_diagonal, scalar_apply])
    have hsing : (aeval cC h).det = 0 := by
      have h1 : ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ aeval cC h) *ᵥ u = 0 := by
        rw [hH, kron_sub, sub_mulVec, ← hKpow, ← hDpow, hpowu, sub_self]
      have h2 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu0, h1⟩
      rw [det_kronecker, det_one, one_pow, one_mul] at h2
      exact pow_eq_zero_iff (Nat.succ_ne_zero m) |>.1 (by simpa using h2)
    have h0mem : (0 : ℂ) ∈ spectrum ℂ (aeval cC h) := by
      rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det, hsing]; exact not_isUnit_zero
    rw [spectrum.map_polynomial_aeval_of_nonempty cC h
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ cC)] at h0mem
    obtain ⟨l, hl, hl0⟩ := h0mem
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hl
    have hlroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l := by rw [hcpc]; exact hl
    simp only [h, eval_sub, eval_pow, eval_mul, eval_C, eval_ofNat] at hl0
    set fl := eval l (F.map (algebraMap ℤ ℂ))
    set gl := eval l (G.map (algebraMap ℤ ℂ))
    by_cases hf : fl = 0
    · have hzg : z = gl := by
        rw [hf, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero] at hl0
        exact sub_eq_zero.1 (pow_eq_zero_iff (Nat.succ_ne_zero m) |>.1 hl0)
      have := hX l (t : ℂ) hlroot (by rw [← Complex.ofReal_pow, ht]; norm_num)
      rw [show eval l (F.map (algebraMap ℤ ℂ)) = 0 from hf, mul_zero, zero_add] at this
      rw [hzg]; exact this
    · have hω : ((z - gl) / fl) ^ (m + 1) = 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero _ hf)]; linear_combination hl0
      have := hX l ((z - gl) / fl) hlroot hω
      change ‖(z - gl) / fl * fl + gl‖ ≤ X at this
      rwa [div_mul_cancel₀ _ hf, sub_add_cancel] at this
  have hmon : Nz.charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : Nz.charpoly.natDegree = n * (m + 1) := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have := liouville_of_root (by exact_mod_cast h0) hmon hζroot hX1 hroots
  rwa [hdeg, Complex.norm_real, Real.norm_eq_abs] at this

end QuiverMutation
