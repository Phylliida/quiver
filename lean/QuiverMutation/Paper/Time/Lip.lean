import QuiverMutation.Paper.Time.Run

/-!
# Lipschitz bounds for the exact sign decisions (Paper §8.3)

"The entries of `K(U)` and `adj M(t)` are Laurent polynomials whose derivatives are at most `𝓗` on `[1, D]`."
We prove explicit Lipschitz bounds on `[1, T]` by telescoping products in the Leibniz expansion:

* `abs_prod_sub_prod_le`, `abs_det_sub_le`, `abs_adj_sub_le`;
* `KU_lip`: `|K(U)(t)_{ij} - K(U)(t')_{ij}| ≤ LK n b T |t - t'|` for `|U_{ij}| ≤ b`, `t, t' ∈ [0, T]`;
* `adjM_lip`: the same for `adj M(t)` with exponents `|k_{ij}| ≤ n - 2`, `t, t' ∈ [1, T]`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n m : ℕ}

lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) {E δ : ℝ} (hE : 0 ≤ E)
    (hδ : 0 ≤ δ) (hf : ∀ i ∈ s, |f i| ≤ E) (hg : ∀ i ∈ s, |g i| ≤ E) (hd : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * E ^ (s.card - 1) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hg a (Finset.mem_insert_self a s)
    have hda := hd a (Finset.mem_insert_self a s)
    have hPf : |∏ i ∈ s, f i| ≤ E ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |f i| ≤ ∏ _i ∈ s, E :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i hi => hf i (Finset.mem_insert_of_mem hi)
        _ = E ^ s.card := Finset.prod_const _
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |f a - g a| * |∏ i ∈ s, f i| ≤ δ * E ^ s.card :=
      mul_le_mul hda hPf (abs_nonneg _) hδ
    have h2 : |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ E * (s.card * E ^ (s.card - 1) * δ) :=
      mul_le_mul hga ih' (abs_nonneg _) hE
    have h3 : E * (s.card * E ^ (s.card - 1) * δ) ≤ s.card * E ^ s.card * δ := by
      rcases Nat.eq_zero_or_pos s.card with h0 | h0
      · rw [h0]; simp
      · have : E * E ^ (s.card - 1) = E ^ s.card := by
          rw [← pow_succ']; congr 1; omega
        have e2 : E * (↑s.card * E ^ (s.card - 1) * δ) = ↑s.card * (E * E ^ (s.card - 1)) * δ := by ring
        rw [e2, this]
    push_cast
    nlinarith [h1, h2, h3]

lemma abs_units_smul (e : ℤˣ) (x : ℝ) : |e • x| = |x| := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- **Lipschitz bound for determinants.** -/
lemma abs_det_sub_le {k : ℕ} (A A' : Matrix (Fin k) (Fin k) ℝ) {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ E) (hA' : ∀ i j, |A' i j| ≤ E) (hd : ∀ i j, |A i j - A' i j| ≤ δ) :
    |A.det - A'.det| ≤ k.factorial * (k * E ^ (k - 1) * δ) := by
  rw [det_apply, det_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, A' (σ i) i| ≤
      k * E ^ (k - 1) * δ := by
    intro σ
    rw [← smul_sub, abs_units_smul]
    have := abs_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => A' (σ i) i) hE hδ
      (fun i _ => hA _ _) (fun i _ => hA' _ _) (fun i _ => hd _ _)
    simpa using this
  refine (Finset.sum_le_sum fun σ _ => this σ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Lipschitz bound for adjugates.** -/
lemma abs_adj_sub_le {k : ℕ} (A A' : Matrix (Fin k) (Fin k) ℝ) {E δ : ℝ} (hE : 1 ≤ E) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ E) (hA' : ∀ i j, |A' i j| ≤ E) (hd : ∀ i j, |A i j - A' i j| ≤ δ) (i j : Fin k) :
    |A.adjugate i j - A'.adjugate i j| ≤ k.factorial * (k * E ^ (k - 1) * δ) := by
  rw [adjugate_apply, adjugate_apply]
  have hs : ∀ a, |(Pi.single i (1 : ℝ) : Fin k → ℝ) a| ≤ E := fun a => by
    rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
  refine abs_det_sub_le _ _ (by linarith) hδ (fun a b => ?_) (fun a b => ?_) (fun a b => ?_)
  · rw [updateRow_apply]; split_ifs
    · exact hs b
    · exact hA a b
  · rw [updateRow_apply]; split_ifs
    · exact hs b
    · exact hA' a b
  · rw [updateRow_apply, updateRow_apply]; split_ifs
    · simpa using hδ
    · exact hd a b

/-- A bound for adjugate entries. -/
lemma abs_adj_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {E : ℝ} (hE : 1 ≤ E) (hA : ∀ i j, |A i j| ≤ E)
    (i j : Fin k) : |A.adjugate i j| ≤ k.factorial * E ^ k := by
  rw [adjugate_apply]
  have := Matrix.det_le (A := A.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := E) (fun a b => by
    rw [updateRow_apply]; split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
    · exact hA a b)
  simpa [nsmul_eq_mul] using this

/-! ### `K(U)(t)` -/

lemma abs_sandwich_sub_le {k : ℕ} (L X X' R : Matrix (Fin k) (Fin k) ℝ) {b Δ : ℝ} (hb : 0 ≤ b)
    (hL : ∀ i j, |L i j| ≤ b) (hR : ∀ i j, |R i j| ≤ b) (hX : ∀ i j, |X i j - X' i j| ≤ Δ) (i j : Fin k) :
    |(L * X * R) i j - (L * X' * R) i j| ≤ k ^ 2 * b ^ 2 * Δ := by
  simp only [mul_apply, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ c a : Fin k, |L i a * X a c * R c j - L i a * X' a c * R c j| ≤ b * Δ * b := by
    intro c a
    rw [show L i a * X a c * R c j - L i a * X' a c * R c j = L i a * (X a c - X' a c) * R c j by ring,
      abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hL i a) (hX a c) (abs_nonneg _) hb) (hR c j) (abs_nonneg _)
      (mul_nonneg hb ((abs_nonneg _).trans (hX a c)))
  calc ∑ c, |∑ a, (L i a * X a c * R c j - L i a * X' a c * R c j)|
      ≤ ∑ c, ∑ a, |L i a * X a c * R c j - L i a * X' a c * R c j| :=
        Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin k, ∑ _a : Fin k, b * Δ * b := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => this c a
    _ = k ^ 2 * b ^ 2 * Δ := by simp; ring

lemma abs_sandwich_le {k : ℕ} (L X R : Matrix (Fin k) (Fin k) ℝ) {b E : ℝ} (hb : 0 ≤ b)
    (hL : ∀ i j, |L i j| ≤ b) (hR : ∀ i j, |R i j| ≤ b) (hX : ∀ i j, |X i j| ≤ E) (i j : Fin k) :
    |(L * X * R) i j| ≤ k ^ 2 * b ^ 2 * E := by
  have := abs_sandwich_sub_le L X 0 R hb hL hR (fun a c => by simpa using hX a c) i j
  simpa using this

/-- The Lipschitz constant for `K(U)(t)` on `[0, T]`. -/
noncomputable def LK (k : ℕ) (b T : ℝ) : ℝ := k ^ 2 * b ^ 2 * (k.factorial * (k * (b * (1 + T)) ^ (k - 1) * b))

/-- **`K(U)(t)` is Lipschitz on `[0, T]`.** -/
theorem KU_lip {U : Mat n} {b : ℝ} (hb : 1 ≤ b) (hU : ∀ i j, |(U i j : ℝ)| ≤ b) {T t t' : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (ht' : 0 ≤ t') (ht'T : t' ≤ T) (i j : Fin n) :
    |KU U t i j - KU U t' i j| ≤ LK n b T * |t - t'| := by
  have hT : 0 ≤ T := ht.trans htT
  have hent : ∀ s, 0 ≤ s → s ≤ T → ∀ a c, |pen U s a c| ≤ b * (1 + T) := by
    intro s hs hsT a c
    simp only [pen, add_apply, smul_apply, transpose_apply, smul_eq_mul, toReal, map_apply, Int.coe_castRingHom]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs]
    nlinarith [hU a c, hU c a, abs_nonneg ((U c a : ℝ))]
  have hdiff : ∀ a c, |pen U t a c - pen U t' a c| ≤ b * |t - t'| := by
    intro a c
    simp only [pen, add_apply, smul_apply, transpose_apply, smul_eq_mul, toReal, map_apply, Int.coe_castRingHom]
    rw [show (U a c : ℝ) + t * U c a - ((U a c : ℝ) + t' * U c a) = (t - t') * U c a by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hU c a) (abs_nonneg _)
  have hE : 1 ≤ b * (1 + T) := by nlinarith
  have hadj := abs_adj_sub_le (pen U t) (pen U t') hE (by positivity) (hent t ht htT) (hent t' ht' ht'T) hdiff
  have hL : ∀ a c, |(-(toReal U)ᵀ) a c| ≤ b := fun a c => by
    simp [toReal, hU c a]
  have hR : ∀ a c, |(toReal U) a c| ≤ b := fun a c => by simp [toReal, hU a c]
  have := abs_sandwich_sub_le (-(toReal U)ᵀ) (pen U t).adjugate (pen U t').adjugate (toReal U) (by linarith)
    hL hR hadj i j
  unfold KU
  refine this.trans (le_of_eq ?_)
  unfold LK; ring

/-- A bound for the entries of `K(U)(t)` on `[0, T]`. -/
theorem KU_le {U : Mat n} {b : ℝ} (hb : 1 ≤ b) (hU : ∀ i j, |(U i j : ℝ)| ≤ b) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (i j : Fin n) :
    |KU U t i j| ≤ n ^ 2 * b ^ 2 * (n.factorial * (b * (1 + T)) ^ n) := by
  have hT : 0 ≤ T := ht.trans htT
  have hent : ∀ a c, |pen U t a c| ≤ b * (1 + T) := by
    intro a c
    simp only [pen, add_apply, smul_apply, transpose_apply, smul_eq_mul, toReal, map_apply, Int.coe_castRingHom]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht]
    nlinarith [hU a c, hU c a, abs_nonneg ((U c a : ℝ))]
  have hE : 1 ≤ b * (1 + T) := by nlinarith
  have hL : ∀ a c, |(-(toReal U)ᵀ) a c| ≤ b := fun a c => by simp [toReal, hU c a]
  have hR : ∀ a c, |(toReal U) a c| ≤ b := fun a c => by simp [toReal, hU a c]
  exact abs_sandwich_le _ _ _ (by linarith) hL hR (abs_adj_le _ hE hent) i j

/-! ### `adj M(t)` -/

lemma pow_lip {T t t' : ℝ} (hT : 1 ≤ T) (ht : 1 ≤ t) (htT : t ≤ T) (ht' : 1 ≤ t') (ht'T : t' ≤ T) (a : ℕ) :
    |t ^ a - t' ^ a| ≤ a * T ^ (a - 1) * |t - t'| := by
  have := abs_prod_sub_prod_le (E := T) (δ := |t - t'|) (Finset.range a) (fun _ => t) (fun _ => t')
    (by linarith) (abs_nonneg (t - t'))
    (fun _ _ => by rw [abs_of_nonneg (by linarith)]; exact htT)
    (fun _ _ => by rw [abs_of_nonneg (by linarith)]; exact ht'T) (fun _ _ => le_rfl)
  simpa using this

/-- **Lipschitz bound for `(-t)^e`** on `[1, T]`, `|e| ≤ N`. -/
lemma zpow_lip {T t t' : ℝ} (hT : 1 ≤ T) (ht : 1 ≤ t) (htT : t ≤ T) (ht' : 1 ≤ t') (ht'T : t' ≤ T)
    {e : ℤ} {N : ℕ} (he : |e| ≤ N) :
    |(-t) ^ e| ≤ T ^ N ∧ |(-t) ^ e - (-t') ^ e| ≤ N * T ^ N * |t - t'| := by
  have h0 : 0 < t := by linarith
  have h0' : 0 < t' := by linarith
  have hTN : ∀ a : ℕ, a ≤ N → T ^ (a - 1) ≤ T ^ N := fun a ha => pow_le_pow_right₀ hT (by omega)
  rcases le_or_gt 0 e with he0 | he0
  · lift e to ℕ using he0
    rw [zpow_natCast, zpow_natCast]
    have heN : e ≤ N := by rw [abs_of_nonneg (by positivity)] at he; exact_mod_cast he
    refine ⟨?_, ?_⟩
    · rw [abs_pow, abs_neg, abs_of_pos h0]
      exact (pow_le_pow_left₀ h0.le htT e).trans (pow_le_pow_right₀ hT heN)
    · rw [neg_pow, neg_pow t', ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (pow_lip hT ht htT ht' ht'T e).trans ?_
      have h1 : (e : ℝ) ≤ N := by exact_mod_cast heN
      have h2 := hTN e heN
      have h3 : (0 : ℝ) ≤ T ^ (e - 1) := by positivity
      nlinarith [abs_nonneg (t - t'), mul_le_mul h1 h2 h3 (by positivity : (0 : ℝ) ≤ N)]
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, e = -(a : ℤ) := ⟨(-e).toNat, by omega⟩
    have haN : a ≤ N := by rw [abs_neg, Nat.abs_cast] at he; exact_mod_cast he
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    have hx : 1 ≤ |(-t) ^ a| := by rw [abs_pow, abs_neg, abs_of_pos h0]; exact one_le_pow₀ ht
    have hy : 1 ≤ |(-t') ^ a| := by rw [abs_pow, abs_neg, abs_of_pos h0']; exact one_le_pow₀ ht'
    have hx0 : (-t) ^ a ≠ 0 := by intro h; rw [h, abs_zero] at hx; linarith
    have hy0 : (-t') ^ a ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
    refine ⟨?_, ?_⟩
    · rw [abs_inv]
      exact (inv_le_one_of_one_le₀ hx).trans (one_le_pow₀ hT)
    · rw [inv_sub_inv hx0 hy0, abs_div, abs_mul]
      have hd : |(-t') ^ a - (-t) ^ a| ≤ a * T ^ (a - 1) * |t - t'| := by
        rw [neg_pow, neg_pow t, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
        exact pow_lip hT ht htT ht' ht'T a
      have hprod : 1 ≤ |(-t) ^ a| * |(-t') ^ a| := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      have h1 : (a : ℝ) ≤ N := by exact_mod_cast haN
      have h2 := hTN a haN
      have h3 : (0 : ℝ) ≤ T ^ (a - 1) := by positivity
      have h4 : a * T ^ (a - 1) * |t - t'| ≤ N * T ^ N * |t - t'| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul h1 h2 h3 (by positivity)
      have h5 : 0 ≤ N * T ^ N * |t - t'| := by positivity
      nlinarith

/-- The entry bound `E_M = (β + 2) T^{n-1}` for `M(t)` on `[1, T]`. -/
noncomputable def EM (k : ℕ) (β T : ℝ) : ℝ := (β + 2) * T ^ (k - 1)

/-- The Lipschitz constant for `adj M(t)` on `[1, T]`. -/
noncomputable def LM (k : ℕ) (β T : ℝ) : ℝ :=
  k.factorial * (k * EM k β T ^ (k - 1) * ((β + 1) * (k - 1 : ℕ) * T ^ (k - 1)))

open Plane.Laurent in
lemma pencil_entry {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) {β : ℝ}
    (hβ : ∀ i j, |(B i j : ℝ)| ≤ β) {T s s' : ℝ} (hT : 1 ≤ T) (hs : 1 ≤ s) (hsT : s ≤ T) (hs' : 1 ≤ s')
    (hs'T : s' ≤ T) (a c : Fin (m + 1)) :
    |pencilM B (coeff B) s a c| ≤ (β + 2) * T ^ m ∧
      |pencilM B (coeff B) s a c - pencilM B (coeff B) s' a c| ≤ (β + 1) * m * T ^ m * |s - s'| := by
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0 0)
  have hTm : T ≤ T ^ m := le_self_pow₀ hT (by omega)
  have hTm1 : 1 ≤ T ^ m := one_le_pow₀ hT
  have hfac : 1 ≤ (β + 1) * m * T ^ m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 1 ≤ (β + 1) * m := by nlinarith
    nlinarith
  have hd0 : 0 ≤ |s - s'| := abs_nonneg _
  simp only [pencilM]
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [show 1 + s - (1 + s') = s - s' by ring]; nlinarith
  · have hk : |coeff B a c| ≤ (m : ℤ) := by
      have := coeff_bound hb co h2.ne'; rw [abs_le] at this ⊢; omega
    obtain ⟨z1, z2⟩ := zpow_lip hT hs hsT hs' hs'T (show |coeff B a c| ≤ ((m : ℕ) : ℤ) by exact_mod_cast hk)
    have hB := hβ a c
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_neg]
      nlinarith [abs_nonneg ((-s) ^ coeff B a c), mul_le_mul hB z1 (abs_nonneg _) hβ0]
    · rw [show -(B a c : ℝ) * (-s) ^ coeff B a c - -(B a c : ℝ) * (-s') ^ coeff B a c =
          -(B a c : ℝ) * ((-s) ^ coeff B a c - (-s') ^ coeff B a c) by ring, abs_mul, abs_neg]
      have := mul_le_mul hB z2 (abs_nonneg _) hβ0
      nlinarith
  · have hca : B c a ≠ 0 := by rw [hb]; exact neg_ne_zero.2 (ne_of_lt h3)
    have hk : |1 - coeff B c a| ≤ (m : ℤ) := by
      have := coeff_bound hb co hca; rw [abs_le] at this ⊢; omega
    obtain ⟨z1, z2⟩ := zpow_lip hT hs hsT hs' hs'T (show |1 - coeff B c a| ≤ ((m : ℕ) : ℤ) by exact_mod_cast hk)
    have hB := hβ c a
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      nlinarith [abs_nonneg ((-s) ^ (1 - coeff B c a)), mul_le_mul hB z1 (abs_nonneg _) hβ0]
    · rw [show (B c a : ℝ) * (-s) ^ (1 - coeff B c a) - (B c a : ℝ) * (-s') ^ (1 - coeff B c a) =
          (B c a : ℝ) * ((-s) ^ (1 - coeff B c a) - (-s') ^ (1 - coeff B c a)) by ring, abs_mul]
      have := mul_le_mul hB z2 (abs_nonneg _) hβ0
      nlinarith
  · simp only [abs_zero, sub_zero]
    exact ⟨by nlinarith, by nlinarith⟩

open Plane.Laurent in
/-- **`adj M(t)` is Lipschitz on `[1, T]`** (exponents of Lemma 4.3, `n ≥ 2`). -/
theorem adjM_lip {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) {β : ℝ}
    (hβ : ∀ i j, |(B i j : ℝ)| ≤ β) {T t t' : ℝ} (hT : 1 ≤ T) (ht : 1 ≤ t) (htT : t ≤ T) (ht' : 1 ≤ t')
    (ht'T : t' ≤ T) (i j : Fin (m + 1)) :
    |adjM B t i j - adjM B t' i j| ≤ LM (m + 1) β T * |t - t'| := by
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0 0)
  have hE : 1 ≤ (β + 2) * T ^ m := by have := one_le_pow₀ (n := m) hT; nlinarith
  have := abs_adj_sub_le (pencilM B (coeff B) t) (pencilM B (coeff B) t') hE (by positivity)
    (fun a c => (pencil_entry hb co hm hβ hT ht htT ht' ht'T a c).1)
    (fun a c => (pencil_entry hb co hm hβ hT ht' ht'T ht htT a c).1)
    (fun a c => (pencil_entry hb co hm hβ hT ht htT ht' ht'T a c).2) i j
  unfold adjM
  refine this.trans (le_of_eq ?_)
  simp only [LM, EM, Nat.add_sub_cancel]
  ring

end QuiverMutation.Paper
