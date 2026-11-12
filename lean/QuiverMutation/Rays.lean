import QuiverMutation.Depth
import QuiverMutation.NoStuck

/-!
# Lemma `rays` (writeup §6.6)

Let `x, y ∈ Δ⁺` with `α = (x, y) ≥ 2`, and suppose `x' = αy - x ∈ Δ⁺` with `φ(x') < φ(x)` for a
functional `φ` positive on the simple roots. Then `dp(x') < dp(x)`.

Instead of Dyer's canonical roots we use the root sequence `e₀ = x'`, `e₁ = y`,
`e_{k+2} = α e_{k+1} - e_k` (so `e₂ = x`). By the recurrence, `φ(e_k)` is positive and strictly
increasing for `k ≥ 1`, so the `e_k` (`k ≥ 1`) are distinct positive roots. If a word `w` sent `x`
but not `x'` out of `Δ⁺`, the integers `Σ_i (w e_k)_i` would be positive at `k = 0` and negative at
`k = 2`, hence negative for all `k ≥ 2`, and `w` would have infinitely many inversions.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Depth

/-- The root sequence through `x'` and `y`. -/
def rseq (α : ℤ) (x' y : Vec n) : ℕ → Vec n
  | 0 => x'
  | 1 => y
  | (k + 2) => α • rseq α x' y (k + 1) - rseq α x' y k

/-- A sequence with `f_{k+2} = α f_{k+1} - f_k`, `α ≥ 2`, positive at `0, 1` and with
`f₀ < f₂`, is positive and increasing from `k = 1` on. -/
lemma rec_pos {α : ℝ} (hα : 2 ≤ α) {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) = α * f (k + 1) - f k)
    (h0 : 0 < f 0) (h1 : 0 < f 1) (h02 : f 0 < f 2) : ∀ k, 1 ≤ k → 0 < f k ∧ f k < f (k + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨h1, ?_⟩
    have := hf 0
    nlinarith
  | succ k hk ih =>
    obtain ⟨hpos, hinc⟩ := ih
    have hk2 := hf k
    have hk1 : f (k + 1 + 1) = α * f (k + 1) - f k := by simpa using hk2
    refine ⟨by linarith, ?_⟩
    have := hf (k + 1)
    nlinarith

/-- A sequence with `f_{k+2} = α f_{k+1} - f_k`, `α ≥ 2`, with `f₀ > 0 > f₂` is negative and
decreasing from `k = 2` on. -/
lemma rec_neg {α : ℝ} (hα : 2 ≤ α) {g : ℕ → ℝ} (hg : ∀ k, g (k + 2) = α * g (k + 1) - g k)
    (h0 : 0 < g 0) (h2 : g 2 < 0) : ∀ k, 2 ≤ k → g k < 0 ∧ g (k + 1) < g k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨h2, ?_⟩
    have e2 := hg 0
    have e3 := hg 1
    by_cases h1 : 0 ≤ g 1
    · nlinarith
    · push Not at h1
      nlinarith
  | succ k hk ih =>
    obtain ⟨hneg, hdec⟩ := ih
    refine ⟨by linarith, ?_⟩
    have := hg (k + 1)
    have h' : g (k + 1 + 1) = α * g (k + 1) - g k := by simpa using hg k
    nlinarith

lemma ev_sub_smul (φ : Fin n → ℝ) (a : ℤ) (v w : Vec n) :
    ev φ (a • v - w) = a * ev φ v - ev φ w := by
  simp only [ev, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring

lemma ev_pos_of_nonneg {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {v : Vec n} (hv : Nonneg v)
    (hv0 : v ≠ 0) : 0 < ev φ v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
  have hterm : ∀ j ∈ Finset.univ, 0 ≤ φ j * (v j : ℝ) := fun j _ =>
    mul_nonneg (hφ j).le (by exact_mod_cast hv j)
  have hpos : 0 < φ i * (v i : ℝ) :=
    mul_pos (hφ i) (by exact_mod_cast lt_of_le_of_ne (hv i) (Ne.symm hi))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hterm (Finset.mem_univ i))

/-- **Lemma `rays`.** -/
theorem rays {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {x y : Vec n}
    (hx : PosRoot B x) (hy : PosRoot B y) (hα : 2 ≤ bil (cartan B) x y)
    (hx' : PosRoot B (bil (cartan B) x y • y - x))
    (hφx : ev φ (bil (cartan B) x y • y - x) < ev φ x) :
    dp (cartan B) (bil (cartan B) x y • y - x) < dp (cartan B) x := by
  set S := cartan B
  have hS : IsCartanLike S := isCartanLike_cartan hB
  have hneg : ∀ i j, i ≠ j → S i j ≤ 0 := fun i j hij => by
    simp only [S, cartan, if_neg hij]; exact neg_nonpos.2 (abs_nonneg _)
  set α := bil S x y
  set x' := α • y - x
  set e := rseq α x' y
  have hbilxy : bil S y x = α := bil_comm hS y x
  -- the sequence consists of real roots with consecutive pairings `α`
  have hseq : ∀ k, IsRealRoot S (e k) ∧ IsRealRoot S (e (k + 1)) ∧ bil S (e k) (e (k + 1)) = α := by
    intro k
    induction k with
    | zero =>
      refine ⟨hx'.1, hy.1, ?_⟩
      show bil S (α • y - x) y = α
      have h1 := hy.1.bil_self hS
      simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h1]
      have : x ⬝ᵥ (S *ᵥ y) = α := rfl
      rw [this]; ring
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have he : e (k + 2) = -(reflMat S (e (k + 1)) *ᵥ e k) := by
        show α • e (k + 1) - e k = _
        rw [reflMat_mulVec, bil_comm hS, h3]; abel
      refine ⟨h2, ?_, ?_⟩
      · rw [he]; exact ((h2.reflMat_isW hS).isRealRoot h1).neg hS
      · show bil S (e (k + 1)) (α • e (k + 1) - e k) = α
        have h4 := h2.bil_self hS
        have h5 : bil S (e (k + 1)) (e k) = α := by rw [bil_comm hS]; exact h3
        simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h4 h5 ⊢
        rw [h4, h5]; ring
  have he2 : e 2 = x := by
    show α • y - x' = x
    simp only [x']; abel
  -- the values of `φ`
  set f : ℕ → ℝ := fun k => ev φ (e k)
  have hf : ∀ k, f (k + 2) = (α : ℝ) * f (k + 1) - f k := fun k => ev_sub_smul φ α _ _
  have hαR : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hf0 : 0 < f 0 := ev_pos_of_nonneg hφ hx'.2 (realRoot_ne_zero hB hx'.1)
  have hf1 : 0 < f 1 := ev_pos_of_nonneg hφ hy.2 (realRoot_ne_zero hB hy.1)
  have hf02 : f 0 < f 2 := by
    show ev φ x' < ev φ (e 2); rw [he2]; exact hφx
  have hinc := rec_pos hαR hf hf0 hf1 hf02
  have hmono : ∀ j k, 1 ≤ j → j < k → f j < f k := by
    intro j k hj hjk
    induction k, hjk using Nat.le_induction with
    | base => exact (hinc j hj).2
    | succ k hk ih => exact ih.trans (hinc k (by omega)).2
  have hinj : ∀ j k, 1 ≤ j → 1 ≤ k → e j = e k → j = k := by
    intro j k hj hk hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono j k hj h; simp only [f, hjk] at this; exact lt_irrefl _ this
    · have := hmono k j hk h; simp only [f, hjk] at this; exact lt_irrefl _ this
  have hev_nonpos : ∀ v : Vec n, Nonpos v → ev φ v ≤ 0 := by
    intro v hv
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hφ i).le (by exact_mod_cast hv i)
  have hpos : ∀ k, 1 ≤ k → PosRoot B (e k) := by
    intro k hk
    refine ⟨(hseq k).1, ?_⟩
    rcases realRoot_nonneg_or_nonpos B hB (hseq k).1 with h | h
    · exact h
    · exfalso; have := hev_nonpos _ h; have := (hinc k hk).1; simp only [f] at this; linarith
  -- the main argument
  by_contra hle
  push Not at hle
  obtain ⟨l, hlen, hl⟩ := exists_dp (exists_word_out hS hx.1)
  obtain ⟨i, l'', rfl⟩ : ∃ i l'', l = i :: l'' := by
    cases l with
    | nil => exact absurd (by simpa [prod] using hx.2) hl
    | cons i l'' => exact ⟨i, l'', rfl⟩
  simp only [List.length_cons] at hlen
  have hx'' : Nonneg (prod S l'' *ᵥ x) := nonneg_of_lt_dp (by omega)
  have hex : prod S l'' *ᵥ x = simple i := by
    by_contra hne
    apply hl
    rw [prod_cons, ← mulVec_mulVec]
    exact r_nonneg_of_ne hS hneg ((isW_prod l'').isRealRoot hx.1) hx'' hne
  have hx'l : Nonneg (prod S l'' *ᵥ x') := nonneg_of_lt_dp (by omega)
  have hwx' : Nonneg (prod S (i :: l'') *ᵥ x') := by
    rw [prod_cons, ← mulVec_mulVec]
    refine r_nonneg_of_ne hS hneg ((isW_prod l'').isRealRoot hx'.1) hx'l (fun h => ?_)
    have hxx : x' = x := by
      have h1 : prod S l''.reverse *ᵥ (prod S l'' *ᵥ x') =
          prod S l''.reverse *ᵥ (prod S l'' *ᵥ x) := by rw [h, hex]
      simpa [mulVec_mulVec, prod_reverse_mul hS] using h1
    rw [hxx] at hφx; exact lt_irrefl _ hφx
  set w := prod S (i :: l'')
  set g : ℕ → ℝ := fun k => ∑ j, ((w *ᵥ e k) j : ℝ)
  have hg : ∀ k, g (k + 2) = (α : ℝ) * g (k + 1) - g k := by
    intro k
    show ∑ j, ((w *ᵥ (α • e (k + 1) - e k)) j : ℝ) = _
    simp only [g, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum_pos : ∀ v : Vec n, Nonneg v → v ≠ 0 → 0 < ∑ j, (v j : ℝ) := by
    intro v hv hv0
    have := ev_pos_of_nonneg (φ := fun _ => (1 : ℝ)) (fun _ => one_pos) hv hv0
    simpa [ev] using this
  have hwroot : ∀ k, IsRealRoot S (w *ᵥ e k) := fun k => (isW_prod _).isRealRoot (hseq k).1
  have hg0 : 0 < g 0 := hsum_pos _ hwx' (realRoot_ne_zero hB (hwroot 0))
  have hg2 : g 2 < 0 := by
    have hout : ¬ Nonneg (w *ᵥ e 2) := by rw [he2]; exact hl
    have hnp : Nonpos (w *ᵥ e 2) := (realRoot_nonneg_or_nonpos B hB (hwroot 2)).resolve_left hout
    have := hsum_pos (-(w *ᵥ e 2)) (fun j => by simp; exact hnp j)
      (neg_ne_zero.2 (realRoot_ne_zero hB (hwroot 2)))
    simp only [Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib] at this
    show ∑ j, ((w *ᵥ e 2) j : ℝ) < 0
    linarith
  have hneg' := rec_neg hαR hg hg0 hg2
  have hout : ∀ k, 2 ≤ k → ¬ Nonneg (w *ᵥ e k) := by
    intro k hk hnn
    have := (hneg' k hk).1
    have : 0 ≤ g k := Finset.sum_nonneg fun j _ => by exact_mod_cast hnn j
    linarith
  have hfin := invW_finite hB (isW_prod (S := cartan B) (i :: l''))
  have hsub : Set.range (fun k : ℕ => e (k + 2)) ⊆
      {u : Vec n | PosRoot B u ∧ ¬ Nonneg (w *ᵥ u)} := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hpos (k + 2) (by omega), hout (k + 2) (by omega)⟩
  have hinf : (Set.range fun k : ℕ => e (k + 2)).Infinite :=
    Set.infinite_range_of_injective fun a b h => by
      have := hinj (a + 2) (b + 2) (by omega) (by omega) h; omega
  exact hinf (hfin.subset hsub)

end Depth

end QuiverMutation
