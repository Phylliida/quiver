import QuiverMutation.SignCoh.Ham

/-!
# Leading parts and the Hamiltonian lemma (MI.md §A)

Fix an additive weight `f` and `d ≥ 1`. For `Φ ∈ G B S` with `S ⊆ {f ≥ d}`:
* `IsGElt.raise_f`: `Φ_m − 1` raises the `f`-degree by `≥ d`;
* the `f`-degree-`d` parts `W_m` of `U_m = Φ_m(1)` are additive in `m` (`lead_add`) and closed:
  `E_{m'} W_m = E_m W_{m'}` (`lead_closed`, from the Poisson condition);
* **Hamiltonian lemma** (`ham_lemma`): an additive closed family `W` with no constant terms is `W_m = E_m h` for
  `h = hamOf W`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- The `f`-homogeneous part of `f`-degree `d`. -/
noncomputable def hpart (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (F : PS n) : PS n :=
  fun a => if f a = d then coeff a F else 0

@[simp] lemma coeff_hpart (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (F : PS n) (a : Fin n →₀ ℕ) :
    coeff a (hpart f d F) = if f a = d then coeff a F else 0 := rfl

lemma hpart_add (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (F G : PS n) :
    hpart f d (F + G) = hpart f d F + hpart f d G := by
  ext a; simp only [coeff_hpart, map_add]; split_ifs <;> simp

lemma hpart_sub (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (F G : PS n) :
    hpart f d (F - G) = hpart f d F - hpart f d G := by
  ext a; simp only [coeff_hpart, map_sub]; split_ifs <;> simp

lemma hpart_eq_zero_of_degGe {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {F : PS n} (h : DegGe f (d + 1) F) :
    hpart f d F = 0 := by
  ext a; simp only [coeff_hpart, map_zero]
  split_ifs with ha
  · by_contra hne; have := h a hne; omega
  · rfl

lemma hpart_one {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) : hpart f d (1 : PS n) = 0 := by
  classical
  ext a; simp only [coeff_hpart, coeff_one, map_zero]
  split_ifs with h1 h2 <;> try rfl
  subst h2; simp at h1; omega

lemma hpart_euler (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (m : Wt n) (F : PS n) :
    hpart f d (euler m F) = euler m (hpart f d F) := by
  ext a; simp only [coeff_hpart, coeff_euler]; split_ifs <;> simp

/-- If the `f`-degree-`d` part vanishes and `F` has `f`-degree `≥ d`, it has `f`-degree `≥ d+1`. -/
lemma degGe_succ_of_hpart {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {F : PS n} (h : DegGe f d F)
    (h0 : hpart f d F = 0) : DegGe f (d + 1) F := fun a ha => by
  have h1 := h a ha
  by_contra hlt
  have hfa : f a = d := by omega
  have := congrArg (coeff a) h0
  simp only [coeff_hpart, hfa, if_true, map_zero] at this
  exact ha this

/-! ### The action raises the `f`-degree -/

namespace IsGElt

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n}

lemma exists_of_coeff_one_sub (h : IsGElt B S Φ) (m : Wt n) (F : PS n) (c : Fin n →₀ ℕ)
    (hc : coeff c ((1 - Φ m) F) ≠ 0) :
    ∃ p ∈ antidiagonal c, p.2 ≠ 0 ∧ p.2 ∈ S ∧ coeff p.1 F ≠ 0 := by
  classical
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, h.coeff_apply] at hc
  have hcF : coeff c F = ∑ p ∈ antidiagonal c, coeff p.1 F * (if p.2 = 0 then 1 else 0) := by
    rw [Finset.sum_eq_single (c, 0)]
    · simp
    · intro p hp hpc
      rw [mem_antidiagonal] at hp
      rw [if_neg, mul_zero]
      intro h2; apply hpc; rw [h2, add_zero] at hp; ext1 <;> simp [hp, h2]
    · intro hc'; exact absurd (mem_antidiagonal.2 (add_zero c)) hc'
  rw [hcF, ← Finset.sum_sub_distrib] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [← mul_sub] at hne
  have h1 : coeff p.1 F ≠ 0 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  by_cases he : p.2 = 0
  · exfalso; apply h2; rw [if_pos he, he, h.coeff_one_zero, sub_self]
  · rw [if_neg he, zero_sub, neg_ne_zero] at h2
    exact ⟨p, hp, he, h.supp _ _ he h2, h1⟩

/-- `1 − Φ_m` raises the `f`-degree by `d` when `S ⊆ {f ≥ d}`. -/
lemma raise_f (h : IsGElt B S Φ) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hS : ∀ a ∈ S, d ≤ f a) (m : Wt n)
    {e : ℕ} {F : PS n} (hF : DegGe f e F) : DegGe f (e + d) ((1 - Φ m) F) := fun c hc => by
  obtain ⟨p, hp, _, hp2, h1⟩ := h.exists_of_coeff_one_sub m F c hc
  rw [mem_antidiagonal] at hp
  rw [← hp, map_add]
  exact Nat.add_le_add (hF _ h1) (hS _ hp2)

lemma raise_f' (h : IsGElt B S Φ) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hS : ∀ a ∈ S, d ≤ f a) (m : Wt n)
    {e : ℕ} {F : PS n} (hF : DegGe f e F) : DegGe f (e + d) (Φ m F - F) := by
  have := (h.raise_f hS m hF).neg
  simpa using this

/-- `U_m − 1` has `f`-degree `≥ d`. -/
lemma degGe_U (h : IsGElt B S Φ) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hS : ∀ a ∈ S, d ≤ f a) (m : Wt n) :
    DegGe f d (Φ m 1 - 1) := by
  simpa using h.raise_f' hS m (DegGe.of_zero (f := f) (1 : PS n))

end IsGElt

/-! ### Brackets with `1` -/

lemma wbr_one_one (B : Mat n) (m m' : Wt n) : wbr B m m' (1 : PS n) 1 = 0 := by
  have := wbr_ym B m m' 0 0
  simp only [ym, omp, om_zero_left, pair_zero_right, sub_zero, add_zero, Int.cast_zero, zero_smul] at this
  simpa [ym] using this

lemma wbr_one_right (B : Mat n) (m m' : Wt n) (F : PS n) : wbr B m m' F 1 = euler m' F := by
  refine congrFun (IsCL.ext (f := fun F => wbr B m m' F 1) (g := fun F => euler m' F)
    (IsCL.wbr_left B m m' 1) (IsCL.ofLin _ fun d F hF => hF.euler m') (fun a => ?_)) F
  show wbr B m m' (ym a) (ym 0) = euler m' (ym a)
  rw [wbr_ym]; ext c; classical simp [ym, coeff_monomial, omp]; split_ifs <;> simp_all

lemma wbr_one_left (B : Mat n) (m m' : Wt n) (G : PS n) : wbr B m m' 1 G = -euler m G := by
  refine congrFun (IsCL.ext (f := fun G => wbr B m m' 1 G) (g := fun G => -euler m G)
    (IsCL.wbr_right B m m' 1) ⟨fun x y => by simp; abel, fun r x => by simp,
      fun d x hx => (hx.euler m).neg⟩ (fun a => ?_)) G
  show wbr B m m' (ym 0) (ym a) = -euler m (ym a)
  rw [wbr_ym]; ext c; classical simp [ym, coeff_monomial, omp]; split_ifs <;> simp_all

/-! ### Leading parts -/

namespace IsGElt

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ}

lemma lead_add (h : IsGElt B S Φ) (hS : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d) (m m' : Wt n) :
    hpart f d (Φ (m + m') 1) = hpart f d (Φ m 1) + hpart f d (Φ m' 1) := by
  have e : Φ (m + m') 1 = Φ m 1 * Φ m' 1 := by rw [← h.mult, one_mul]
  have e2 : Φ m 1 * Φ m' 1 = (Φ m 1 - 1) + (Φ m' 1 - 1) + 1 + (Φ m 1 - 1) * (Φ m' 1 - 1) := by ring
  rw [e, e2, hpart_add, hpart_add, hpart_add, hpart_one hd,
    hpart_eq_zero_of_degGe (((h.degGe_U hS m).mul (h.degGe_U hS m')).mono (by omega)),
    hpart_sub, hpart_sub, hpart_one hd]
  simp

lemma lead_closed (h : IsGElt B S Φ) (hS : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d) (m m' : Wt n) :
    euler m' (hpart f d (Φ m 1)) = euler m (hpart f d (Φ m' 1)) := by
  have hP : wbr B m m' (Φ m 1) (Φ m' 1) = 0 := by
    rw [← h.poisson, wbr_one_one, map_zero]
  set u := Φ m 1 - 1
  set v := Φ m' 1 - 1
  have hu : Φ m 1 = u + 1 := by simp [u]
  have hv : Φ m' 1 = v + 1 := by simp [v]
  have e : wbr B m m' (Φ m 1) (Φ m' 1) = wbr B m m' u v + euler m' u - euler m v := by
    simp only [hu, hv, ← wbrL_apply, map_add, LinearMap.add_apply]
    simp only [wbrL_apply, wbr_one_one, wbr_one_left, wbr_one_right, euler_one]
    abel
  rw [e] at hP
  have h2 := congrArg (hpart f d) hP
  rw [hpart_sub, hpart_add, hpart_eq_zero_of_degGe
    ((DegGe.wbr B m m' (h.degGe_U hS m) (h.degGe_U hS m')).mono (by omega)), zero_add,
    hpart_euler, hpart_euler] at h2
  have hu' : hpart f d u = hpart f d (Φ m 1) := by simp [u, hpart_sub, hpart_one hd]
  have hv' : hpart f d v = hpart f d (Φ m' 1) := by simp [v, hpart_sub, hpart_one hd]
  rw [hu', hv'] at h2
  have : hpart f d (0 : PS n) = 0 := by ext a; simp
  rw [this] at h2
  exact sub_eq_zero.1 h2

end IsGElt

/-! ### The Hamiltonian lemma -/

/-- The Hamiltonian of a closed family: `h_a = (Σ_i a_i W_{e_i}(a)) / Σ_i a_i²`. -/
noncomputable def hamOf (W : Wt n → PS n) : PS n := fun a =>
  (∑ i, (a i : ℚ) * coeff a (W (Pi.single i 1))) / (∑ i, (a i : ℚ) ^ 2)

lemma coeff_hamOf (W : Wt n → PS n) (a : Fin n →₀ ℕ) :
    coeff a (hamOf W) = (∑ i, (a i : ℚ) * coeff a (W (Pi.single i 1))) / (∑ i, (a i : ℚ) ^ 2) := rfl

lemma pair_single (i : Fin n) (a : Fin n →₀ ℕ) : pair (Pi.single i 1) a = a i := by
  classical
  simp [pair, Pi.single_apply]

/-- **Hamiltonian lemma.** -/
theorem ham_lemma (W : Wt n →+ PS n) (hc : ∀ m m', euler m' (W m) = euler m (W m'))
    (h0 : ∀ m, coeff 0 (W m) = 0) (m : Wt n) : W m = euler m (hamOf W) := by
  classical
  ext a
  rw [coeff_euler]
  by_cases ha : a = 0
  · subst ha; simp [h0]
  -- `W` is ℤ-linear
  have hlin : W m = ∑ i, m i • W (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single m]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (m i) = m i • (Pi.single i 1 : Wt n) by
      ext j; simp [Pi.single_apply]]
    exact map_zsmul W (m i) _
  have hcl : ∀ i j, (a j : ℚ) * coeff a (W (Pi.single i 1)) = (a i : ℚ) * coeff a (W (Pi.single j 1)) := by
    intro i j
    have := congrArg (coeff a) (hc (Pi.single i 1) (Pi.single j 1))
    simpa [coeff_euler, pair_single] using this
  have hpos : (∑ i, (a i : ℚ) ^ 2) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hall; push_neg at hall; exact ha (Finsupp.ext hall)
    have : (0 : ℚ) < ∑ i, (a i : ℚ) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
    exact this.ne'
  have hi : ∀ i, coeff a (W (Pi.single i 1)) = (a i : ℚ) * coeff a (hamOf W) := by
    intro i
    rw [coeff_hamOf, mul_div_assoc', eq_div_iff hpos, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (a j : ℚ) * hcl i j
  rw [hlin, map_sum]
  simp only [← Int.cast_smul_eq_zsmul ℚ, coeff_smul, hi, pair, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end QuiverMutation.SignCoh
