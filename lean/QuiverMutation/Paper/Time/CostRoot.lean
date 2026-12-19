import QuiverMutation.Paper.Time.CostHorner

/-!
# Cost of the isolation step (step 3), for every monotone bill

* `sturmSeq_facts`: every element of the Sturm sequence of an `ℓ`-term polynomial with coefficients at most `X`
  has at most `ℓ` terms and coefficients at most `chainB ℓ X = (2ℓ)!(ℓX)^{2ℓ}` (the subresultant bound,
  `SubresChain.lean`);
* `pprsC_cost`, `sturmSeqC_cost`, `rootLoC_cost`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly Costed QuiverMutation.LP

/-- The coefficient bound for the Sturm sequence of an `ℓ`-term polynomial with coefficients at most `X`. -/
def chainB (ℓ X : ℕ) : ℕ := (2 * ℓ).factorial * (ℓ * X) ^ (2 * ℓ)

/-! ### Lengths -/

lemma length_nextRem_le {a b : List ℤ} (hb : toPoly b ≠ 0) : (nextRem a b).length ≤ b.length := by
  have h1 := premF_lt hb (trim a).length a le_rfl
  have h2 : (nextRem a b).length ≤ ((premF b (trim a).length a).2).length := by
    simp only [nextRem]
    refine (length_trim_le _).trans ?_
    simp [scale, prim]
  have h3 := length_trim_le b
  omega

lemma pprs_length_le : ∀ (f : ℕ) (a b : List ℤ), (pprs f a b).length ≤ f + 1
  | 0, a, b => by simp [pprs]
  | f + 1, a, b => by
    simp only [pprs]; split_ifs
    · simp
    · simp only [List.length_cons]; have := pprs_length_le f b (nextRem a b); omega

lemma pprs_elem_length : ∀ (f : ℕ) (a b : List ℤ) {ℓ : ℕ}, a.length ≤ ℓ → b.length ≤ ℓ →
    ∀ s ∈ pprs f a b, s.length ≤ ℓ
  | 0, a, b, ℓ, ha, _ => by intro s hs; simp [pprs] at hs; rw [hs]; exact ha
  | f + 1, a, b, ℓ, ha, hb => by
    intro s hs
    simp only [pprs] at hs
    split_ifs at hs with h
    · simp at hs; rw [hs]; exact ha
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact ha
      · exact pprs_elem_length f b (nextRem a b) hb
          ((length_nextRem_le (toPoly_ne_of_trim h)).trans hb) s hs

/-! ### Coefficients -/

lemma derivL_length (A : List ℤ) : (Dyadic.derivL A).length = A.length - 1 := by simp [Dyadic.derivL]

lemma abs_derivL_le {A : List ℤ} {X : ℕ} (h : ∀ c ∈ A, |c| ≤ X) (k : ℕ) :
    |(Dyadic.derivL A).getD k 0| ≤ A.length * X := by
  rw [Dyadic.getD_derivL]
  by_cases hk : k + 1 < A.length
  · rw [List.getD_eq_getElem _ _ hk, abs_mul]
    have h1 := h _ (List.getElem_mem hk)
    have h2 : |((k + 1 : ℕ) : ℤ)| ≤ A.length := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk.le
    calc |((k + 1 : ℕ) : ℤ)| * |A[k + 1]| ≤ A.length * X :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = ((A.length * X : ℕ) : ℤ) := by push_cast; ring
  · rw [List.getD_eq_default _ _ (by omega)]; simp; positivity

lemma abs_coeff_toPoly_le {A : List ℤ} {X : ℕ} (h : ∀ c ∈ A, |c| ≤ X) (k : ℕ) :
    |(toPoly A).coeff k| ≤ X := by
  rw [coeff_toPoly]
  by_cases hk : k < A.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

lemma mem_of_getD {A : List ℤ} {c : ℤ} (hc : c ∈ A) : ∃ k, A.getD k 0 = c := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  exact ⟨k, List.getD_eq_getElem _ _ hk⟩

lemma natDegree_toPoly_le_length (A : List ℤ) : (toPoly A).natDegree ≤ A.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_toPoly, List.getD_eq_default _ _ (by omega)]

/-- **The Sturm sequence of `A`**: lengths and coefficients. -/
theorem sturmSeq_facts {A : List ℤ} (hA : toPoly A ≠ 0) {ℓ X : ℕ} (hlen : A.length ≤ ℓ) (hX : 1 ≤ X)
    (hc : ∀ c ∈ A, |c| ≤ X) : ∀ s ∈ sturmSeq A, s.length ≤ ℓ ∧ ∀ c ∈ s, |c| ≤ chainB ℓ X := by
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · exfalso; apply hA
      have : A = [] := List.length_eq_zero_iff.1 (by omega)
      rw [this]; rfl
    · exact h
  set Cb : ℤ := ((ℓ * X : ℕ) : ℤ)
  have hCb : 1 ≤ Cb := by simp only [Cb]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA' : ∀ k, |(toPoly A).coeff k| ≤ Cb := fun k =>
    (abs_coeff_toPoly_le hc k).trans (by simp only [Cb]; push_cast; exact_mod_cast Nat.le_mul_of_pos_left X hℓ)
  have hG' : ∀ k, |(toPoly (Dyadic.derivL A)).coeff k| ≤ Cb := fun k => by
    rw [coeff_toPoly]
    refine (abs_derivL_le hc k).trans ?_
    simp only [Cb]; push_cast; exact_mod_cast Nat.mul_le_mul_right _ hlen
  have hbound := pprs_chain_bound (F := A) (G := Dyadic.derivL A) (fun i => ⟨hA' i, hG' i⟩) hCb
    (trim A).length A (Dyadic.derivL A) 1 0 0 1 (Inv.init _ _) hA
    (by
      intro h
      rw [degL_eq, degL_eq, Dyadic.toPoly_derivL]
      rw [Dyadic.toPoly_derivL] at h
      exact natDegree_derivative_lt (fun h0 => h (derivative_of_natDegree_zero h0)))
    le_rfl le_rfl
  have hd0 := natDegree_toPoly_le_length A
  have hd1 := natDegree_toPoly_le_length (Dyadic.derivL A)
  rw [derivL_length] at hd1
  have hcb : ((toPoly A).natDegree + (toPoly (Dyadic.derivL A)).natDegree).factorial *
      Cb ^ ((toPoly A).natDegree + (toPoly (Dyadic.derivL A)).natDegree) ≤ (chainB ℓ X : ℤ) := by
    have hk : (toPoly A).natDegree + (toPoly (Dyadic.derivL A)).natDegree ≤ 2 * ℓ := by omega
    unfold chainB; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hk) (pow_le_pow_right₀ hCb hk) (by positivity)
      (by positivity)
  have hCbB : Cb ≤ (chainB ℓ X : ℤ) := by
    unfold chainB; simp only [Cb]
    have h1 : 1 ≤ (2 * ℓ).factorial := Nat.factorial_pos _
    have h2 : ℓ * X ≤ (ℓ * X) ^ (2 * ℓ) := Nat.le_self_pow (by omega) _
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_left _ h1))
  intro s hs
  refine ⟨pprs_elem_length _ _ _ hlen ((derivL_length A).symm ▸ (by omega)) s hs, fun c hcs => ?_⟩
  obtain ⟨k, rfl⟩ := mem_of_getD hcs
  rcases hbound s hs with rfl | rfl | h
  · exact (by rw [← coeff_toPoly]; exact (hA' k).trans hCbB)
  · exact (by rw [← coeff_toPoly]; exact (hG' k).trans hCbB)
  · exact (h k).trans hcb

/-! ### Monotonicity of the bills -/

lemma opB_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    opB mb a b ≤ opB mb a' b' := by
  unfold opB; have := hmb (a + 1) (a' + 1) (b + 1) (b' + 1) (by omega) (by omega); omega

lemma premBits_mono {la la' lb lb' sa sa' sb sb' : ℕ} (h1 : la ≤ la') (h2 : lb ≤ lb') (h3 : sa ≤ sa')
    (h4 : sb ≤ sb') : premBits la lb sa sb ≤ premBits la' lb' sa' sb' := by
  unfold premBits; have := Nat.mul_le_mul h1 (Nat.add_le_add_right h4 2); omega

lemma nextRemBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {la la' lb lb' sa sa' sb sb' : ℕ} (h1 : la ≤ la')
    (h2 : lb ≤ lb') (h3 : sa ≤ sa') (h4 : sb ≤ sb') :
    nextRemBill mb la lb sa sb ≤ nextRemBill mb la' lb' sa' sb' := by
  have hp := premBits_mono h1 h2 h3 h4
  have ho := opB_mono hmb hp hp
  unfold nextRemBill
  have e1 : 2 * la ^ 2 + la * (2 * premBits la lb sa sb + 2) + la ≤
      2 * la' ^ 2 + la' * (2 * premBits la' lb' sa' sb' + 2) + la' := by
    have := Nat.pow_le_pow_left h1 2
    have := Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) 2)
    omega
  have := Nat.mul_le_mul e1 ho
  have := Nat.mul_le_mul h1 (Nat.add_le_add_right hp 1)
  have := Nat.mul_le_mul h1 (Nat.add_le_add_right h3 1)
  have := Nat.mul_le_mul h2 (Nat.add_le_add_right h4 1)
  omega

lemma derivBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {l l' s s' : ℕ} (h1 : l ≤ l') (h2 : s ≤ s') :
    derivBill mb l s ≤ derivBill mb l' s' :=
  Nat.mul_le_mul h1 (opB_mono hmb (size_mono' h1) h2)

/-! ### The Sturm sequence and the isolation step -/

/-- **Cost of the primitive Sturm sequence.** -/
theorem pprsC_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {ℓ S : ℕ} :
    ∀ (f : ℕ) (a b : List ℤ), b.length ≤ ℓ → (∀ s ∈ pprs f a b, s.length ≤ ℓ ∧ maxBits s ≤ S) →
      (pprsC mb f a b).cost ≤ f * (ℓ + 1 + nextRemBill mb ℓ ℓ S S)
  | 0, _, _, _, _ => Nat.zero_le _
  | f + 1, a, b, hb, h => by
    simp only [pprsC, cost_bind, cost_tick]
    split_ifs with hb0
    · simp only [cost_pure]; rw [Nat.succ_mul]; omega
    · simp only [cost_bind, cost_tick, cost_pure]
      have hpprs : pprs (f + 1) a b = a :: pprs f b (nextRem a b) := by simp only [pprs, if_neg hb0]
      have ha := h a (by rw [hpprs]; exact List.mem_cons_self)
      obtain ⟨l, hl⟩ := pprs_head f b (nextRem a b)
      have hbm := h b (by rw [hpprs, hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hc : (nextRem a b).length ≤ ℓ := (length_nextRem_le (toPoly_ne_of_trim hb0)).trans hb
      have ih := pprsC_cost hmb f b (nextRem a b) hc fun s hs => h s (by rw [hpprs]; exact List.mem_cons_of_mem _ hs)
      have hn := nextRemBill_mono hmb ha.1 hbm.1 ha.2 hbm.2
      rw [Nat.succ_mul]; omega

/-- The bill of the Sturm sequence of an `ℓ`-term polynomial whose sequence has `S`-bit coefficients. -/
def sturmBill (mb : ℕ → ℕ → ℕ) (ℓ S : ℕ) : ℕ :=
  derivBill mb ℓ S + ℓ + 1 + ℓ * (ℓ + 1 + nextRemBill mb ℓ ℓ S S)

lemma maxBits_le_of_abs {l : List ℤ} {X : ℕ} (h : ∀ c ∈ l, |c| ≤ X) : maxBits l ≤ Nat.size X :=
  maxBits_le fun c hc => size_mono' (by
    have h1 := h c hc
    have h2 : (c.natAbs : ℤ) ≤ X := by rw [Int.natCast_natAbs]; exact h1
    exact_mod_cast h2)

/-- **Cost of the Sturm sequence of `A`.** -/
theorem sturmSeqC_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {A : List ℤ} (hA : toPoly A ≠ 0) {ℓ X : ℕ}
    (hlen : A.length ≤ ℓ) (hX : 1 ≤ X) (hc : ∀ c ∈ A, |c| ≤ X) :
    (sturmSeqC mb A).cost ≤ sturmBill mb ℓ (Nat.size (chainB ℓ X)) := by
  have hf := sturmSeq_facts hA hlen hX hc
  have hXB : X ≤ chainB ℓ X := by
    have hℓ : 1 ≤ ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · exfalso; apply hA
        have : A = [] := List.length_eq_zero_iff.1 (by omega)
        rw [this]; rfl
      · exact h
    unfold chainB
    have h1 : 1 ≤ (2 * ℓ).factorial := Nat.factorial_pos _
    have h2 : X ≤ ℓ * X := Nat.le_mul_of_pos_left X hℓ
    have h3 : ℓ * X ≤ (ℓ * X) ^ (2 * ℓ) := Nat.le_self_pow (by omega) _
    exact h2.trans (h3.trans (Nat.le_mul_of_pos_left _ h1))
  simp only [sturmSeqC, cost_bind, cost_tick]
  have hp := pprsC_cost hmb (ℓ := ℓ) (S := Nat.size (chainB ℓ X)) (trim A).length A (Dyadic.derivL A)
    (by rw [derivL_length]; omega) fun s hs => ⟨(hf s hs).1, maxBits_le_of_abs (hf s hs).2⟩
  have hd := derivBill_mono hmb hlen (maxBits_le_of_abs fun c hc' => (hc c hc').trans (by exact_mod_cast hXB))
  have ht := length_trim_le A
  have := Nat.mul_le_mul_right (ℓ + 1 + nextRemBill mb ℓ ℓ (Nat.size (chainB ℓ X)) (Nat.size (chainB ℓ X)))
    (ht.trans hlen)
  unfold sturmBill; omega

lemma hvalBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {ℓ S sN sN' P : ℕ} (h : sN ≤ sN') :
    hvalBill mb ℓ S sN P ≤ hvalBill mb ℓ S sN' P := by
  unfold hvalBill hvalStep
  have h1 := Nat.mul_le_mul_left ℓ h
  have h2 := hmb (sN + 1) (sN' + 1) (Nat.size ℓ + S + ℓ * sN + 1) (Nat.size ℓ + S + ℓ * sN' + 1) (by omega) (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

lemma vatBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {k ℓ S P sb sb' : ℕ} (h : sb ≤ sb') :
    vatBill mb k ℓ S P sb ≤ vatBill mb k ℓ S P sb' := by
  unfold vatBill
  have := Nat.mul_le_mul_left k (hvalBill_mono (ℓ := ℓ) (S := S) (P := P) hmb (show P + sb + 2 ≤ P + sb' + 2 by omega))
  omega

lemma bisect_bounds (ss : List (List ℤ)) (P : ℕ) : ∀ (f lo hi vhi bT : ℕ), lo ≤ hi → hi ≤ bT →
    (bisect ss P f lo hi vhi).1 ≤ (bisect ss P f lo hi vhi).2 ∧ (bisect ss P f lo hi vhi).2 ≤ bT
  | 0, lo, hi, _, _, h1, h2 => ⟨h1, h2⟩
  | f + 1, lo, hi, vhi, bT, h1, h2 => by
    simp only [bisect]
    split_ifs with h3 h4
    · exact ⟨h1, h2⟩
    · exact bisect_bounds ss P f _ _ _ bT (by omega) h2
    · exact bisect_bounds ss P f _ _ _ bT (by omega) (by omega)

lemma lnorm_le {F : List ℤ} {X : ℕ} (hc : ∀ c ∈ F, |c| ≤ X) : Exact.lnorm F ≤ F.length * X := by
  unfold Exact.lnorm
  induction F with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hc a List.mem_cons_self
    have h2 := ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')
    push_cast; linarith

lemma bTop_le {F : List ℤ} {X ℓ : ℕ} (P : ℕ) (hlen : F.length ≤ ℓ) (hc : ∀ c ∈ F, |c| ≤ X) :
    bTop F P ≤ ℓ * X * 2 ^ (P - 1) := by
  unfold bTop rootR
  apply Nat.mul_le_mul_right
  have h1 := lnorm_le hc
  have h0 := lnorm_nonneg' F
  have : (Exact.lnorm F).toNat ≤ F.length * X := by omega
  exact this.trans (Nat.mul_le_mul_right _ hlen)

lemma gcdL_mem (F : List ℤ) : gcdL F ∈ sturmSeq F := by
  unfold gcdL
  obtain ⟨l, hl⟩ := pprs_head (trim F).length F (Dyadic.derivL F)
  rw [sturmSeq, hl, List.getLastD_cons]; exact List.getLastD_mem_cons

/-- The bill of step 3 (isolation and simplicity test) for an `ℓ`-term `f` with coefficients at most `X`. -/
def rootBill (mb : ℕ → ℕ → ℕ) (ℓ X P : ℕ) : ℕ :=
  sturmBill mb ℓ (Nat.size (chainB ℓ X)) + (ℓ * (Nat.size X + 1) + P + Nat.size (ℓ * X * 2 ^ (P - 1)) + 2) +
    2 * vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ X)) P (Nat.size (ℓ * X * 2 ^ (P - 1))) +
    Nat.size (ℓ * X * 2 ^ (P - 1)) * (2 * Nat.size (ℓ * X * 2 ^ (P - 1)) + 2 +
      vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ X)) P (Nat.size (ℓ * X * 2 ^ (P - 1)))) +
    sturmBill mb ℓ (Nat.size (chainB ℓ (chainB ℓ X))) +
    2 * vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ (chainB ℓ X))) P (Nat.size (ℓ * X * 2 ^ (P - 1)))

/-- **Cost of step 3** (isolation of the largest real root, simplicity test). -/
theorem rootLoC_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {F : List ℤ} (hF : MonicL F) {ℓ X : ℕ} (P : ℕ)
    (hlen : F.length ≤ ℓ) (hX : 1 ≤ X) (hc : ∀ c ∈ F, |c| ≤ X) : (rootLoC mb F P).cost ≤ rootBill mb ℓ X P := by
  have hF0 := hF.toPoly_ne
  have hf := sturmSeq_facts hF0 hlen hX hc
  have hk : (sturmSeq F).length ≤ ℓ + 1 :=
    (pprs_length_le _ _ _).trans (by have := length_trim_le F; omega)
  have hl : ∀ s ∈ sturmSeq F, s.length ≤ ℓ := fun s hs => (hf s hs).1
  have hS : ∀ s ∈ sturmSeq F, ∀ c ∈ s, Nat.size c.natAbs ≤ (Nat.size (chainB ℓ X)) := fun s hs c hc' =>
    size_mono' (by have h1 := (hf s hs).2 c hc'
                   have h2 : (c.natAbs : ℤ) ≤ chainB ℓ X := by rw [Int.natCast_natAbs]; exact h1
                   exact_mod_cast h2)
  have hbT := bTop_le P hlen hc
  have hsbT : Nat.size (bTop F P) ≤ Nat.size (ℓ * X * 2 ^ (P - 1)) := size_mono' hbT
  -- the gcd chain
  have hg := gcdL_mem F
  have hg0 := gcdL_ne hF0
  have hgf := hf _ hg
  have hX1 : 1 ≤ chainB ℓ X := by
    unfold chainB
    have : 1 ≤ ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · exfalso; apply hF0
        have : F = [] := List.length_eq_zero_iff.1 (by omega)
        rw [this]; rfl
      · exact h
    exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos (by omega) (by omega)) _)
  have hgfacts := sturmSeq_facts hg0 hgf.1 hX1 hgf.2
  have hkg : (sturmSeq (gcdL F)).length ≤ ℓ + 1 :=
    (pprs_length_le _ _ _).trans (by have := length_trim_le (gcdL F); have := hgf.1; omega)
  have hlg : ∀ s ∈ sturmSeq (gcdL F), s.length ≤ ℓ := fun s hs => (hgfacts s hs).1
  have hSg : ∀ s ∈ sturmSeq (gcdL F), ∀ c ∈ s, Nat.size c.natAbs ≤ (Nat.size (chainB ℓ (chainB ℓ X))) := fun s hs c hc' =>
    size_mono' (by have h1 := (hgfacts s hs).2 c hc'
                   have h2 : (c.natAbs : ℤ) ≤ chainB ℓ (chainB ℓ X) := by rw [Int.natCast_natAbs]; exact h1
                   exact_mod_cast h2)
  -- the pieces
  have c1 := sturmSeqC_cost hmb hF0 hlen hX hc
  have c2 := sturmSeqC_cost hmb hg0 hgf.1 hX1 hgf.2
  have v0 := VatC_cost hmb (P := P) (b := 0) hk hl hS (Nat.zero_le (Nat.size (ℓ * X * 2 ^ (P - 1))))
  have vB := VatC_cost hmb (P := P) (b := bTop F P) hk hl hS hsbT
  have hmaxF : maxBits F ≤ Nat.size X := maxBits_le_of_abs hc
  have htick : F.length * (maxBits F + 1) ≤ ℓ * (Nat.size X + 1) := Nat.mul_le_mul hlen (by omega)
  have hR : rootBill mb ℓ X P = sturmBill mb ℓ (Nat.size (chainB ℓ X)) + (ℓ * (Nat.size X + 1) + P + Nat.size (ℓ * X * 2 ^ (P - 1)) + 2) +
      2 * vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ X)) P (Nat.size (ℓ * X * 2 ^ (P - 1))) +
      Nat.size (ℓ * X * 2 ^ (P - 1)) * (2 * Nat.size (ℓ * X * 2 ^ (P - 1)) + 2 + vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ X)) P (Nat.size (ℓ * X * 2 ^ (P - 1)))) +
      sturmBill mb ℓ (Nat.size (chainB ℓ (chainB ℓ X))) + 2 * vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ (chainB ℓ X))) P (Nat.size (ℓ * X * 2 ^ (P - 1))) := rfl
  rw [hR]
  simp only [rootLoC, cost_bind, cost_tick, sturmSeqC_val, VatC_val]
  split_ifs with hvv
  · simp only [cost_pure]
    omega
  · simp only [cost_bind, cost_pure, bisectC_val, sturmSeqC_val]
    have hbis := bisectC_cost (P := P) (bT := ℓ * X * 2 ^ (P - 1)) hmb hk hl hS (Nat.size (bTop F P)) 0 (bTop F P)
      (Vat (sturmSeq F) P (bTop F P)) (Nat.zero_le _) hbT
    have hb2 := bisect_bounds (sturmSeq F) P (Nat.size (bTop F P)) 0 (bTop F P)
      (Vat (sturmSeq F) P (bTop F P)) (ℓ * X * 2 ^ (P - 1)) (Nat.zero_le _) hbT
    set r := bisect (sturmSeq F) P (Nat.size (bTop F P)) 0 (bTop F P) (Vat (sturmSeq F) P (bTop F P))
    have va := VatC_cost hmb (P := P) (b := r.1) hkg hlg hSg (size_mono' (hb2.1.trans hb2.2))
    have vb := VatC_cost hmb (P := P) (b := r.2) hkg hlg hSg (size_mono' hb2.2)
    have hbis' := Nat.mul_le_mul_right (2 * Nat.size (ℓ * X * 2 ^ (P - 1)) + 2 + vatBill mb (ℓ + 1) ℓ (Nat.size (chainB ℓ X)) P (Nat.size (ℓ * X * 2 ^ (P - 1)))) hsbT
    omega

end QuiverMutation.Paper
