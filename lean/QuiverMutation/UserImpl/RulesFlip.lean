import QuiverMutation.UserImpl.RulesPair
import QuiverMutation.NoStuck

/-!
# Rule Flip and its soundness (TERMINATION-LEAN-BLUEPRINT WP2, PROVER-INSIGHTS §R6.2)

**Rule.** At the program's selected move (the first move of `adjMoves n` passing `AdjTest`), with mover `m`,
pivot `p` and `α = G_ab`: if the move is a flip (`ψ(m − αp) < 0`, so the new vector is `αp − m`), `α ≥ 2`, and
some other state vector `k` has `A(p,k) ≤ −2` and `A(2m − αp, p + k) > 0` (`A = U + Uᵀ`), the rule fires.

**Soundness** (`flipFires_contra`), with no limits and no imaginary-cone theorem:
* in the coordinates of the obtuse end (as in `pair_pos_of_obtuse`) the positive system is the standard one;
* `u = 2m − αp = e₀ − e₂` for the bi-infinite chain `e₀ = m, e₁ = p, e_{j+2} = α e_{j+1} − e_j` (`biChain`), and
  `v = p + k = e₀ − e₁` for the chain `e₀ = p, e₁ = −k` (pairing `−A(p,k) ≥ 2`);
* the heights along such a chain are strictly decreasing and change sign (`rec_heights`; `D > 0` from Pair's
  soundness for `u`, automatic for `v`), so the chain consists of distinct positive roots on the left and distinct
  negative roots on the right; since a Weyl group element inverts only finitely many positive roots
  (`posSys_inv_finite`), every coordinate of `w e_j` is `≥ 0` far left and `≤ 0` far right, hence nonincreasing in
  `j` (`rec_noninc`), so `w u ≥ 0` and `w v ≥ 0` for every `w ∈ W` (`biChain_noninc`);
* two integral vectors all of whose Weyl translates are nonnegative have `A ≤ 0` (`wnn_bil_nonpos`: reflect at
  simple roots with positive pairing, the coordinate sum drops).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### Two-term recurrences -/

lemma int_ind {p : ℤ → Prop} (h0 : p 0) (hup : ∀ j, p j → p (j + 1)) (hdown : ∀ j, p j → p (j - 1)) :
    ∀ j, p j := fun j =>
  Int.induction_on j h0 (fun i hi => hup _ hi) (fun i hi => hdown _ hi)

/-- **Lemma M.** A solution of `g(j+2) = α g(j+1) − g(j)` (`α ≥ 2`) that is `≥ 0` far left and `≤ 0` far right is
nonincreasing. -/
lemma rec_noninc {α : ℝ} (hα : 2 ≤ α) {g : ℤ → ℝ} (hrec : ∀ j, g (j + 2) = α * g (j + 1) - g j)
    {N1 N2 : ℤ} (hL : ∀ j, j ≤ N1 → 0 ≤ g j) (hR : ∀ j, N2 ≤ j → g j ≤ 0) : ∀ j, g (j + 1) ≤ g j := by
  have hd : ∀ k, g (k + 2) - g (k + 1) = (g (k + 1) - g k) + (α - 2) * g (k + 1) := fun k => by
    rw [hrec k]; ring
  have hα2 : (0 : ℝ) ≤ α - 2 := by linarith
  intro j
  by_contra hcon
  push_neg at hcon
  set d := g (j + 1) - g j with hddef
  have hd0 : 0 < d := by linarith
  rcases le_or_gt 0 (g (j + 1)) with hpos | hneg
  · have key : ∀ t : ℕ, 0 ≤ g (j + 1 + t) ∧ d ≤ g (j + 1 + t + 1) - g (j + 1 + t) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        refine ⟨hpos, ?_⟩
        have h := hd j
        rw [show j + 1 + 1 = j + 2 by ring]
        nlinarith [mul_nonneg hα2 hpos]
      | succ t ih =>
        obtain ⟨h1, h2⟩ := ih
        have e1 : j + 1 + ((t + 1 : ℕ) : ℤ) = j + 1 + t + 1 := by push_cast; ring
        rw [e1]
        have h3 : 0 ≤ g (j + 1 + t + 1) := by linarith
        refine ⟨h3, ?_⟩
        have h := hd (j + 1 + t)
        rw [show j + 1 + t + 2 = j + 1 + t + 1 + 1 by ring] at h
        nlinarith [mul_nonneg hα2 h3]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, N2 ≤ j + 1 + t + 1 := ⟨(N2 - j).toNat, by omega⟩
    have h1 := key t
    have h2 := hR _ ht
    linarith
  · have key : ∀ t : ℕ, g (j - t) < 0 ∧ d ≤ g (j - t + 1) - g (j - t) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.cast_zero, sub_zero]
        exact ⟨by linarith, le_rfl⟩
      | succ t ih =>
        obtain ⟨h1, h2⟩ := ih
        have e1 : j - ((t + 1 : ℕ) : ℤ) = j - t - 1 := by push_cast; ring
        rw [e1]
        have h := hd (j - t - 1)
        rw [show j - t - 1 + 2 = j - t + 1 by ring, show j - t - 1 + 1 = j - t by ring] at h
        have h3 : d ≤ g (j - t) - g (j - t - 1) := by nlinarith [mul_nonneg hα2 (le_of_lt (neg_pos.2 h1))]
        refine ⟨by linarith, ?_⟩
        rw [show j - t - 1 + 1 = j - t by ring]
        exact h3
    obtain ⟨t, ht⟩ : ∃ t : ℕ, j - t ≤ N1 := ⟨(j - N1).toNat, by omega⟩
    have h1 := key t
    have h2 := hL _ ht
    linarith

/-- **Lemma H.** Heights `h` of a chain with `D = h₀² + h₁² − α h₀ h₁ > 0` and `h₁ < h₀` are strictly decreasing,
positive far left and negative far right. -/
lemma rec_heights {α : ℝ} (hα : 2 ≤ α) {h : ℤ → ℝ} (hrec : ∀ j, h (j + 2) = α * h (j + 1) - h j)
    (hD : 0 < h 0 ^ 2 + h 1 ^ 2 - α * h 0 * h 1) (h10 : h 1 < h 0) :
    (∀ j, h (j + 1) < h j) ∧ (∃ N1, ∀ j, j ≤ N1 → 0 < h j) ∧ (∃ N2, ∀ j, N2 ≤ j → h j < 0) := by
  set D := h 0 ^ 2 + h 1 ^ 2 - α * h 0 * h 1 with hDdef
  have hα2 : (0 : ℝ) ≤ α - 2 := by linarith
  have hinv : ∀ j, h j ^ 2 + h (j + 1) ^ 2 - α * h j * h (j + 1) = D := by
    refine int_ind (by simp [hDdef]) (fun j hj => ?_) (fun j hj => ?_)
    · rw [show j + 1 + 1 = j + 2 by ring, hrec j, ← hj]; ring
    · have h1 := hrec (j - 1)
      rw [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] at h1
      rw [show j - 1 + 1 = j by ring, ← hj, h1]; ring
  have hloc : ∀ j, D = h (j + 1) ^ 2 - h j * h (j + 2) := fun j => by
    rw [← hinv j, hrec j]; ring
  have hd : ∀ k, h (k + 2) - h (k + 1) = (h (k + 1) - h k) + (α - 2) * h (k + 1) := fun k => by
    rw [hrec k]; ring
  have hdec : ∀ j, h (j + 1) < h j := by
    refine int_ind h10 (fun j hj => ?_) (fun j hj => ?_)
    · rw [show j + 1 + 1 = j + 2 by ring]
      by_contra hc
      push_neg at hc
      rcases le_or_gt 0 (h (j + 1)) with h0 | h0
      · have := hloc j
        nlinarith [mul_le_mul hj.le hc h0 (by linarith)]
      · have := hd j
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hα2 h0.le]
    · rw [show j - 1 + 1 = j by ring]
      by_contra hc
      push_neg at hc
      rcases le_or_gt (h j) 0 with h0 | h0
      · have := hloc (j - 1)
        rw [show j - 1 + 1 = j by ring, show j - 1 + 2 = j + 1 by ring] at this
        nlinarith [mul_le_mul_of_nonpos_left hj.le (by linarith : h (j - 1) ≤ 0),
          mul_le_mul_of_nonpos_right hc h0]
      · have := hd (j - 1)
        rw [show j - 1 + 2 = j + 1 by ring, show j - 1 + 1 = j by ring] at this
        nlinarith [mul_nonneg hα2 h0.le]
  -- uniform steps while the sign is constant
  set s := Real.sqrt D with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hD
  have hstep : ∀ j, 0 ≤ h j * h (j + 1) → h (j + 1) ≤ h j - s := by
    intro j hj
    have h1 : D ≤ (h (j + 1) - h j) ^ 2 := by
      have := hinv j
      nlinarith [mul_nonneg hα2 hj]
    have h2 : s ≤ |h (j + 1) - h j| := by
      rw [hsdef, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    rw [abs_of_neg (by linarith [hdec j])] at h2
    linarith
  have hanti : StrictAnti h := strictAnti_int_of_succ_lt hdec
  refine ⟨hdec, ?_, ?_⟩
  · obtain ⟨N1, hN1⟩ : ∃ N, 0 < h N := by
      by_contra hc
      push_neg at hc
      have key : ∀ t : ℕ, h 0 + t * s ≤ h (-(t : ℤ)) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have h1 := hstep (-(t : ℤ) - 1) (mul_nonneg_of_nonpos_of_nonpos (hc _) (hc _))
          rw [show -(t : ℤ) - 1 + 1 = -(t : ℤ) by ring] at h1
          rw [show -(((t + 1 : ℕ) : ℤ)) = -(t : ℤ) - 1 by push_cast; ring]
          push_cast
          linarith
      obtain ⟨T, hT⟩ := exists_nat_gt (-h 0 / s)
      have h1 := key T
      have h2 := hc (-(T : ℤ))
      rw [div_lt_iff₀ hs] at hT
      linarith
    exact ⟨N1, fun j hj => lt_of_lt_of_le hN1 (hanti.antitone hj)⟩
  · obtain ⟨N2, hN2⟩ : ∃ N, h N < 0 := by
      by_contra hc
      push_neg at hc
      have key : ∀ t : ℕ, h (t : ℤ) ≤ h 0 - t * s := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have h1 := hstep (t : ℤ) (mul_nonneg (hc _) (hc _))
          push_cast
          linarith
      obtain ⟨T, hT⟩ := exists_nat_gt (h 0 / s)
      have h1 := key T
      have h2 := hc (T : ℤ)
      rw [div_lt_iff₀ hs] at hT
      linarith
    exact ⟨N2, fun j hj => lt_of_le_of_lt (hanti.antitone hj) hN2⟩

/-! ### Bi-infinite chains -/

/-- The bi-infinite chain `e₀ = a`, `e₁ = b`, `e_{j+2} = α e_{j+1} − e_j`. -/
def biChain (α : ℤ) (a b : Vec n) (j : ℤ) : Vec n :=
  if 0 ≤ j then Accel.chain α a b j.toNat else Accel.chain α b a (1 - j).toNat

lemma biChain_zero (α : ℤ) (a b : Vec n) : biChain α a b 0 = a := by simp [biChain, Accel.chain]

lemma biChain_one (α : ℤ) (a b : Vec n) : biChain α a b 1 = b := by simp [biChain, Accel.chain]

lemma biChain_two (α : ℤ) (a b : Vec n) : biChain α a b 2 = α • b - a := by
  simp [biChain, Accel.chain]

lemma biChain_le_one (α : ℤ) (a b : Vec n) {j : ℤ} (hj : j ≤ 1) :
    biChain α a b j = Accel.chain α b a (1 - j).toNat := by
  rcases lt_or_ge j 0 with h | h
  · simp [biChain, not_le.2 h]
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [biChain, Accel.chain]
    · simp [biChain, Accel.chain]

lemma biChain_ge_zero (α : ℤ) (a b : Vec n) {j : ℤ} (hj : 0 ≤ j) :
    biChain α a b j = Accel.chain α a b j.toNat := by simp [biChain, hj]

lemma biChain_rec (α : ℤ) (a b : Vec n) (j : ℤ) :
    biChain α a b (j + 2) = α • biChain α a b (j + 1) - biChain α a b j := by
  rcases le_or_gt 0 j with hj | hj
  · rw [biChain_ge_zero _ _ _ (by omega), biChain_ge_zero _ _ _ (by omega), biChain_ge_zero _ _ _ hj]
    rw [show (j + 2).toNat = j.toNat + 2 by omega, show (j + 1).toNat = j.toNat + 1 by omega]
    rfl
  · rw [biChain_le_one _ _ _ (by omega), biChain_le_one _ _ _ (by omega), biChain_le_one _ _ _ (by omega)]
    rw [show (1 - j).toNat = (1 - (j + 2)).toNat + 2 by omega,
      show (1 - (j + 1)).toNat = (1 - (j + 2)).toNat + 1 by omega]
    show _ = α • _ - (α • _ - _)
    abel

lemma biChain_root {B : Mat n} (hB : IsSkew B) {a b : Vec n} (ha : IsRealRoot (cartan B) a)
    (hb : IsRealRoot (cartan B) b) : ∀ j, IsRealRoot (cartan B) (biChain (bil (cartan B) a b) a b j) := by
  intro j
  rcases le_or_gt 0 j with hj | hj
  · rw [biChain_ge_zero _ _ _ hj]
    exact (Accel.chain_props hB hb ha j.toNat).1
  · rw [biChain_le_one _ _ _ (by omega), bil_comm (isCartanLike_cartan hB) a b]
    exact (Accel.chain_props hB ha hb (1 - j).toNat).1

/-- **Weyl translates along a chain are nonincreasing** (WNN). -/
theorem biChain_noninc {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hφ : ∀ a, 0 < φ a)
    (hP : PosSys B φ = WPos B 1) {a b : Vec n} (ha : IsRealRoot (cartan B) a) (hb : IsRealRoot (cartan B) b)
    (hα : 2 ≤ bil (cartan B) a b)
    (hD : 0 < ev φ a ^ 2 + ev φ b ^ 2 - (bil (cartan B) a b : ℝ) * ev φ a * ev φ b)
    (hba : ev φ b < ev φ a) {w : Mat n} (hw : IsW (cartan B) w) (i : Fin n) :
    ∀ j, (w *ᵥ biChain (bil (cartan B) a b) a b (j + 1)) i ≤ (w *ᵥ biChain (bil (cartan B) a b) a b j) i := by
  have hS := isCartanLike_cartan hB
  set α := bil (cartan B) a b with hαdef
  set e := biChain α a b with hedef
  have hroot := biChain_root hB ha hb
  have hrec : ∀ j, e (j + 2) = α • e (j + 1) - e j := biChain_rec α a b
  set h : ℤ → ℝ := fun j => ev φ (e j) with hhdef
  have hhrec : ∀ j, h (j + 2) = α * h (j + 1) - h j := by
    intro j; simp only [hhdef]; rw [hrec j, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
  obtain ⟨hdecr, ⟨N1, hN1⟩, ⟨N2, hN2⟩⟩ := rec_heights (α := (α : ℝ)) (by exact_mod_cast hα) hhrec
    (by simp only [hhdef, hedef, biChain_zero, biChain_one]; exact hD)
    (by simp only [hhdef, hedef, biChain_zero, biChain_one]; exact hba)
  have hanti : StrictAnti h := strictAnti_int_of_succ_lt hdecr
  have hinj : Function.Injective e := fun j j' hjj => hanti.injective (by simp only [hhdef, hjj])
  have hinj' : Function.Injective fun j => -e j := fun j j' hjj => hinj (neg_injective hjj)
  set I := {β : Vec n | β ∈ PosSys B φ ∧ w *ᵥ β ∉ PosSys B φ} with hIdef
  have hfin : I.Finite := posSys_inv_finite hB IsW.one hP hw
  have hJ1 : (e ⁻¹' I).Finite := hfin.preimage hinj.injOn
  have hJ2 : ((fun j => -e j) ⁻¹' I).Finite := hfin.preimage hinj'.injOn
  obtain ⟨M1, hM1⟩ := hJ1.bddBelow
  obtain ⟨M2, hM2⟩ := hJ2.bddAbove
  have hnn : ∀ v, v ∈ PosSys B φ → Nonneg v := by
    intro v hv; rw [hP] at hv; obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hv; rw [one_mulVec]; exact hu
  have hL : ∀ j, j ≤ min N1 (M1 - 1) → (0 : ℝ) ≤ ((w *ᵥ e j) i : ℝ) := by
    intro j hj
    have hpos : e j ∈ PosSys B φ := ⟨hroot j, hN1 j (le_trans hj (min_le_left _ _))⟩
    have hnot : e j ∉ I := fun hI => by
      have := hM1 hI; have := min_le_right N1 (M1 - 1); omega
    have hwpos : w *ᵥ e j ∈ PosSys B φ := by
      by_contra hc; exact hnot ⟨hpos, hc⟩
    exact_mod_cast hnn _ hwpos i
  have hR : ∀ j, max N2 (M2 + 1) ≤ j → ((w *ᵥ e j) i : ℝ) ≤ 0 := by
    intro j hj
    have hpos : -e j ∈ PosSys B φ := ⟨(hroot j).neg hS, by
      rw [ev_neg]; have := hN2 j (le_trans (le_max_left _ _) hj); simp only [hhdef] at this; linarith⟩
    have hnot : -e j ∉ I := fun hI => by
      have := hM2 (show j ∈ (fun j => -e j) ⁻¹' I from hI); have := le_max_right N2 (M2 + 1); omega
    have hwpos : w *ᵥ (-e j) ∈ PosSys B φ := by
      by_contra hc; exact hnot ⟨hpos, hc⟩
    have := hnn _ hwpos i
    rw [mulVec_neg, Pi.neg_apply] at this
    have : (w *ᵥ e j) i ≤ 0 := by omega
    exact_mod_cast this
  have hgrec : ∀ j, ((w *ᵥ e (j + 2)) i : ℝ) = α * ((w *ᵥ e (j + 1)) i : ℝ) - ((w *ᵥ e j) i : ℝ) := by
    intro j
    rw [hrec j, mulVec_sub, mulVec_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have := rec_noninc (α := (α : ℝ)) (by exact_mod_cast hα) hgrec hL hR
  intro j
  exact_mod_cast this j

/-! ### Coordinate-sum descent -/

lemma bil_sum_right (S : Mat n) (x : Vec n) (c : Fin n → ℤ) (v : Fin n → Vec n) :
    bil S x (∑ i, c i • v i) = ∑ i, c i * bil S x (v i) := by
  simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- **Coordinate-sum descent** (DESC): two integral vectors all of whose Weyl translates are nonnegative have
nonpositive pairing. -/
theorem wnn_bil_nonpos {B : Mat n} (hB : IsSkew B) :
    ∀ (N : ℕ) (x y : Vec n), (∑ i, x i) ≤ N → (∀ w, IsW (cartan B) w → Nonneg (w *ᵥ x)) →
      (∀ w, IsW (cartan B) w → Nonneg (w *ᵥ y)) → bil (cartan B) x y ≤ 0 := by
  have hS := isCartanLike_cartan hB
  set S := cartan B
  intro N
  induction N with
  | zero => ?_
  | succ N ih => ?_
  all_goals
    intro x y hsum hx hy
    by_cases hall : ∀ i, bil S (simple i) x ≤ 0
    · have hy0 : Nonneg y := by have := hy 1 IsW.one; rwa [one_mulVec] at this
      have hyexp : y = ∑ i, y i • simple i := by
        have := mulVec_eq_sum_simple (1 : Mat n) y
        simpa [one_mulVec] using this
      rw [hyexp, bil_sum_right]
      refine Finset.sum_nonpos fun i _ => ?_
      rw [bil_comm hS x (simple i)]
      exact mul_nonpos_of_nonneg_of_nonpos (hy0 i) (hall i)
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      set c := bil S (simple i) x
      set x' := reflMat S (simple i) *ᵥ x
      have hx'e : x' = x - c • simple i := reflMat_mulVec S (simple i) x
      have hsx : ∑ j, x' j = ∑ j, x j - c := by
        rw [hx'e]; simp [Finset.sum_sub_distrib, simple, Pi.single_apply]
      have hx' : ∀ w, IsW S w → Nonneg (w *ᵥ x') := fun w hw => by
        rw [mulVec_mulVec]; exact hx _ (hw.comp (isW_simple i))
      have hy' : ∀ w, IsW S w → Nonneg (w *ᵥ (reflMat S (simple i) *ᵥ y)) := fun w hw => by
        rw [mulVec_mulVec]; exact hy _ (hw.comp (isW_simple i))
      have hbil : bil S x' (reflMat S (simple i) *ᵥ y) = bil S x y := (isW_simple i).bil_mulVec hS x y
      have hx'0 : Nonneg x' := by have := hx' 1 IsW.one; rwa [one_mulVec] at this
      have hs0 : 0 ≤ ∑ j, x' j := Finset.sum_nonneg fun j _ => hx'0 j
      first
        | (exfalso; push_cast at hsum; omega)
        | (rw [← hbil]; exact ih x' (reflMat S (simple i) *ᵥ y) (by push_cast at hsum ⊢; omega) hx' hy')

/-! ### The core inequality in the coordinates of the obtuse end -/

/-- **Flip soundness, core** (R6.2). -/
theorem flip_core {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hφ : ∀ a, 0 < φ a)
    (hP : PosSys B φ = WPos B 1) {m p k : Vec n} (hm : IsRealRoot (cartan B) m)
    (hp : IsRealRoot (cartan B) p) (hk : IsRealRoot (cartan B) k) (hφp : 0 < ev φ p) (hφk : 0 < ev φ k)
    (hα : 2 ≤ bil (cartan B) m p)
    (hD : 0 < ev φ m ^ 2 + ev φ p ^ 2 - (bil (cartan B) m p : ℝ) * ev φ m * ev φ p)
    (hdec : (bil (cartan B) m p : ℝ) * ev φ p < 2 * ev φ m) (hpk : bil (cartan B) p k ≤ -2) :
    bil (cartan B) (2 • m - bil (cartan B) m p • p) (p + k) ≤ 0 := by
  have hS := isCartanLike_cartan hB
  -- `u = e₀ − e₂` for the chain `m, p`
  have hpm : ev φ p < ev φ m := by
    have : (2 : ℝ) * ev φ p ≤ (bil (cartan B) m p : ℝ) * ev φ p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hα) hφp.le
    linarith
  have hu : ∀ w, IsW (cartan B) w → Nonneg (w *ᵥ (2 • m - bil (cartan B) m p • p)) := by
    intro w hw i
    have hmono := biChain_noninc hB hφ hP hm hp hα hD hpm hw i
    have h0 := hmono 0
    have h1 := hmono 1
    rw [show (0 : ℤ) + 1 = 1 by norm_num, biChain_zero, biChain_one] at h0
    rw [show (1 : ℤ) + 1 = 2 by norm_num, biChain_one, biChain_two] at h1
    have e : 2 • m - bil (cartan B) m p • p = m - (bil (cartan B) m p • p - m) := by abel
    rw [e, mulVec_sub, Pi.sub_apply]
    omega
  -- `v = e₀ − e₁` for the chain `p, −k`
  have hk' : IsRealRoot (cartan B) (-k) := hk.neg hS
  have hβ' : bil (cartan B) p (-k) = -bil (cartan B) p k := by simp [bil, mulVec_neg]
  have hv : ∀ w, IsW (cartan B) w → Nonneg (w *ᵥ (p + k)) := by
    intro w hw i
    have hα' : 2 ≤ bil (cartan B) p (-k) := by rw [hβ']; omega
    have hD' : 0 < ev φ p ^ 2 + ev φ (-k) ^ 2 - (bil (cartan B) p (-k) : ℝ) * ev φ p * ev φ (-k) := by
      rw [ev_neg, hβ']; push_cast
      have : (0 : ℝ) ≤ -(bil (cartan B) p k : ℝ) * ev φ p * ev φ k := by
        have : (0 : ℝ) ≤ -(bil (cartan B) p k : ℝ) := by
          have : (bil (cartan B) p k : ℝ) ≤ -2 := by exact_mod_cast hpk
          linarith
        positivity
      nlinarith [mul_pos hφp hφp]
    have hkp : ev φ (-k) < ev φ p := by rw [ev_neg]; linarith
    have hmono := biChain_noninc hB hφ hP hp hk' hα' hD' hkp hw i
    have h0 := hmono 0
    rw [show (0 : ℤ) + 1 = 1 by norm_num, biChain_zero, biChain_one] at h0
    have e : p + k = p - -k := by abel
    rw [e, mulVec_sub, Pi.sub_apply]
    omega
  exact wnn_bil_nonpos hB _ _ _ (Int.self_le_toNat _) hu hv

/-! ### The coordinates of the obtuse end -/

/-- The coordinates of an obtuse reachable state with positive heights (the transport of `pair_pos_of_obtuse`):
real roots go to real roots of a generalized Cartan matrix, `ψ` to a functional positive on the simple roots,
whose positive system is the standard one, and the form `A` to the Cartan form. -/
theorem obtuse_frame {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n}
    (hγ : Reachable (U + Uᵀ) γ) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri (gram U (γ ∘ π))) (hG2 : ∀ a b, a < b → gram U (γ ∘ π) a b ≤ 0)
    {ψ : Fin n → ℝ} (hpos : ∀ a, 0 < ev ψ (γ a)) :
    ∃ (B0 T : Mat n) (φ : Fin n → ℝ), IsSkew B0 ∧ (∀ a, 0 < φ a) ∧ PosSys B0 φ = WPos B0 1 ∧
      (∀ v, IsRealRoot (U + Uᵀ) v → IsRealRoot (cartan B0) (T *ᵥ v)) ∧
      (∀ v, ev φ (T *ᵥ v) = ev ψ v) ∧
      (∀ v w, bil (cartan B0) (T *ᵥ v) (T *ᵥ w) = bil (U + Uᵀ) v w) := by
  classical
  set S := U + Uᵀ with hSdef
  have hS : IsCartanLike S := isCartanLike_symm_of_unitri hU
  -- the coordinates of the obtuse state (as in `psiFinite_of_obtuse`)
  set P := colMat (γ ∘ π) with hPdef
  set G := Pᵀ * U * P with hGdef
  have hGg : G = gram U (γ ∘ π) := colMat_gram U (γ ∘ π)
  rw [← hGg] at hG1 hG2
  set B0 := quiverOfGram G
  have hB0skew : IsSkew B0 := quiverOfGram_isSkew G
  have hB0up : UpperLabelled B0 := quiverOfGram_upper hG2
  have hcompB0 : companion B0 = G := companion_quiverOfGram hG1
  have hS0 : cartan B0 = G + Gᵀ := by rw [cartan_eq_companion_add hB0skew hB0up, hcompB0]
  have hiso : Pᵀ * S * P = cartan B0 := by
    rw [hS0]; simp only [S, Matrix.mul_add, Matrix.add_mul, G, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    have h2 : U.det = 1 := det_eq_one_of_unitri hU
    simp only [G, det_mul, det_transpose, h2, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pinv := P⁻¹
  have hPP : P * Pinv = 1 := mul_nonsing_inv P hdetP
  have hPinvP : Pinv * P = 1 := nonsing_inv_mul P hdetP
  have hPe : ∀ a, P *ᵥ simple a = γ (π a) := fun a => colMat_mulVec_simple _ a
  have hinv := hγ.moveInv hS
  have htransW : ∀ N, IsWgen S γ N → IsW (cartan B0) (Pinv * N * P) := by
    intro N hN
    refine hN.induction_mem (P := fun N => IsW (cartan B0) (Pinv * N * P)) ?_ ?_ ?_
    · show IsW (cartan B0) (Pinv * 1 * P); rw [Matrix.mul_one, hPinvP]; exact .one
    · intro X Y hX hY
      simp only at hX hY ⊢
      have : Pinv * (X * Y) * P = (Pinv * X * P) * (Pinv * Y * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Pinv, hPP, Matrix.one_mul]
      rw [this]; exact hX.comp hY
    · intro l
      show IsW (cartan B0) (Pinv * reflMat S (γ l) * P)
      have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
      rw [hl, reflMat_transport hiso hPP]
      exact isW_simple _
  have hroot_transport : ∀ v, IsRealRoot S v → IsRealRoot (cartan B0) (Pinv *ᵥ v) := by
    intro v hv
    obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
    obtain ⟨M', l, ε, hM', hε, hk⟩ := hinv.simple_eq i
    have hN : IsWgen S γ (M * M') := (hγ.isWgen_iff hS).2 (hM.comp (hinv.gen_isW M' hM'))
    have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
    have : Pinv *ᵥ (M *ᵥ simple i) =
        ε • ((Pinv * (M * M') * P) *ᵥ simple (π.symm l)) := by
      rw [hk, hl, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [this]
    exact smul_pm_isRealRoot (isCartanLike_cartan hB0skew) hε ((htransW _ hN).isRealRoot (.simple _))
  -- the functional in the coordinates of `Γ`
  set φ : Fin n → ℝ := fun a => ev ψ (γ (π a)) with hφdef
  have hφpos : ∀ a, 0 < φ a := fun a => hpos (π a)
  have hevφ : ∀ w : Vec n, ev φ w = ev ψ (P *ᵥ w) := fun w => by
    rw [colMat_mulVec_eq_sum, ev_sum_smul]
    simp only [ev, φ, Function.comp_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hback : ∀ v : Vec n, P *ᵥ (Pinv *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hPP, one_mulVec]
  have hbil : ∀ v w : Vec n, bil (cartan B0) (Pinv *ᵥ v) (Pinv *ᵥ w) = bil S v w := fun v w => by
    rw [← hiso, ← bil_mulVec_mulVec, hback, hback]
  -- the positive system is the standard one
  have hPos : PosSys B0 φ = WPos B0 1 := by
    ext v
    constructor
    · rintro ⟨hv, hφv⟩
      refine ⟨v, ⟨hv, ?_⟩, by rw [one_mulVec]⟩
      rcases realRoot_nonneg_or_nonpos B0 hB0skew hv with h | h
      · exact h
      · exfalso
        have : ev φ v ≤ 0 := by
          simp only [ev]
          exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hφpos i).le
            (by exact_mod_cast h i)
        linarith
    · rintro ⟨u, ⟨hu, hun⟩, rfl⟩
      rw [one_mulVec]
      exact ⟨hu, ev_pos_of_nonneg hφpos hun (realRoot_ne_zero hB0skew hu)⟩
  exact ⟨B0, Pinv, φ, hB0skew, hφpos, hPos, hroot_transport, fun v => by rw [hevφ, hback], hbil⟩

/-! ### The rule and its soundness -/

open Classical in
/-- **Rule Flip** at the family `C`, at the program's selected move `mv` (mover `m = C (movedOf mv)`, pivot
`p = C (pivotOf mv)`, `α = G_ab`): the move is a flip (`ψ(m − αp) < 0`), `α ≥ 2`, and some other state vector `k`
has `A(p,k) ≤ −2` and `A(2m − αp, p + k) > 0`, where `A = U + Uᵀ`. -/
def FlipFires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ mv, (adjMoves n).find? (fun m => decide (AdjTest U ψ C m)) = some mv ∧
    ev ψ (hurVec U C mv) < 0 ∧ 2 ≤ adjGram U C mv.1 mv.2.1 ∧
    ∃ k, k ≠ movedOf mv ∧ k ≠ pivotOf mv ∧
      bil (U + Uᵀ) (C (pivotOf mv)) (C k) ≤ -2 ∧
      0 < bil (U + Uᵀ) (2 • C (movedOf mv) - adjGram U C mv.1 mv.2.1 • C (pivotOf mv))
        (C (pivotOf mv) + C k)

lemma bil_add_transpose (U : Mat n) (x y : Vec n) : bil (U + Uᵀ) x y = bil U x y + bil U y x := by
  simp only [bil, add_mulVec, dotProduct_add, mulVec_transpose]
  rw [dotProduct_comm x (y ᵥ* U), ← dotProduct_mulVec]

/-- **Flip at a state of the adjacent descent** (soundness): Flip cannot fire at a visited family of a run that
reaches an obtuse visited family with positive heights. -/
theorem flipFires_contra {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C CT : Fin n → Vec n}
    (hv : Visited U ψ C) (h : FlipFires U ψ C) (hvT : Visited U ψ CT) (hgT : IsUnitri (gram U CT))
    (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) (hposT : ∀ a, 0 < ev ψ (CT a)) : False := by
  classical
  obtain ⟨mv, hfind, hflip, hα2, k, hkm, hkp, hpk, hfire⟩ := h
  have htest : AdjTest U ψ C mv := by
    have h1 := List.find?_some hfind
    simpa using h1
  have hab : mv.1 < mv.2.1 := mem_adjMoves.1 (List.mem_of_find?_eq_some hfind)
  have hn : 2 ≤ n := by
    have h1 := mv.2.1.isLt; have h2 : mv.1.val < mv.2.1.val := hab; omega
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  have hPF := psiFinite_of_astep_obtuse hU hn (hvT.reach hU).1 hgT hobT hposT
  have hroot : ∀ j, IsRealRoot (U + Uᵀ) (C j) := isRealRoot_of_astep hU hn hreach
  have hh := hv.heightInv
  have hpos : ∀ j, 0 < ev ψ (C j) := fun j => lt_of_le_of_ne (hh j).1 (hPF.1 _ (hroot j)).symm
  have hdet : IsUnit (colMat C).det :=
    isUnit_det_of_gram hU (π := 1) (by rw [comp_one_perm, colMat_gram]; exact hgram)
  have hmp : movedOf mv ≠ pivotOf mv := by
    unfold movedOf pivotOf; split_ifs
    · exact ne_of_gt hab
    · exact ne_of_lt hab
  -- `A(m, p) = α`
  have h0 : bil U (C mv.2.1) (C mv.1) = 0 := by
    have := hgram.lower mv.2.1 mv.1 hab; rwa [gram_apply] at this
  have hA : bil (U + Uᵀ) (C (movedOf mv)) (C (pivotOf mv)) = adjGram U C mv.1 mv.2.1 := by
    rw [adjGram_apply, bil_add_transpose]
    unfold movedOf pivotOf; split_ifs
    · rw [h0, zero_add]
    · rw [h0, add_zero]
  -- `D(m, p) > 0` (Pair's soundness)
  obtain ⟨Q, hQ⟩ := reachable_of_astep hU hn (hvT.reach hU).1
  have hCQ : (CT ∘ ⇑Q) ∘ ⇑Q.symm = CT := by funext a; simp
  have hG1 : IsUnitri (gram U ((CT ∘ ⇑Q) ∘ ⇑Q.symm)) := by rw [hCQ]; exact hgT
  have hG2 : ∀ a b, a < b → gram U ((CT ∘ ⇑Q) ∘ ⇑Q.symm) a b ≤ 0 := by
    rw [hCQ]; intro a b hab'; rw [gram_apply]; exact hobT a b hab'
  have hD := pair_pos_of_obtuse hU hQ Q.symm hG1 hG2 (fun a => hposT (Q a)) (hroot (movedOf mv))
    (hroot (pivotOf mv)) (ne_of_basis hdet hmp) (hpos _) (hpos _)
  rw [hA] at hD
  -- the decrease of the flip
  have hdec : (adjGram U C mv.1 mv.2.1 : ℝ) * ev ψ (C (pivotOf mv)) < 2 * ev ψ (C (movedOf mv)) := by
    have h1 := htest.2.2
    have h2 : ev ψ (hurVec U C mv) = ev ψ (C (movedOf mv)) -
        adjGram U C mv.1 mv.2.1 * ev ψ (C (pivotOf mv)) := by
      rw [hurVec, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
    rw [abs_of_neg hflip, h2] at h1
    linarith
  -- the coordinates of the obtuse end
  obtain ⟨B0, T, φ, hB0, hφ, hP, hrootT, hevT, hbilT⟩ :=
    obtuse_frame hU hQ Q.symm hG1 hG2 (fun a => hposT (Q a))
  have hcore := flip_core hB0 hφ hP (hrootT _ (hroot (movedOf mv))) (hrootT _ (hroot (pivotOf mv)))
    (hrootT _ (hroot k)) (by rw [hevT]; exact hpos _) (by rw [hevT]; exact hpos _)
    (by rw [hbilT, hA]; exact hα2) (by rw [hevT, hevT, hbilT, hA]; exact hD)
    (by rw [hevT, hevT, hbilT, hA]; exact hdec) (by rw [hbilT]; exact hpk)
  rw [hbilT, hA, ← mulVec_smul, ← mulVec_smul, ← mulVec_sub, ← mulVec_add, hbilT] at hcore
  linarith

end QuiverMutation.UserImpl
