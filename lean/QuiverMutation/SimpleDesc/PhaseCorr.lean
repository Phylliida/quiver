import QuiverMutation.SimpleDesc.PhaseTGen

/-!
# PHASE: the number of fold corrections (`PHASE-PROOF.md` §3, §4.3)

General affine block `A` (library `Affine.AffData A δ`) with a mark-one node `o` (`δ o = 1`):

* `Bset A δ` = positive roots `v ≤ δ` (𝓑 of Lemma 3.1); `Bset_card`: `|𝓑| ≤ 8 r²` (Lemma 3.1(c): roots with
  `v_o = 0` are positive roots of the positive definite block without `o`, `LinN.card_RS_le`; `v ↦ δ − v`);
* `decomp` (Lemma 3.1(b)): every positive root is `v + kδ` with `v ∈ 𝓑`;
* `sum_abs_gv_le` (§4.3, sum of squares): `‖A v‖₁ ≤ 24` for `Q(v) = 2` when the marks are `≤ 6`;
* `Nset_fold_bound`: if `q = A z − L e_o` with `‖z‖_∞ ≤ L/2` and level `−L < 0`, then `N(q)` is finite with at
  most `12 · 8r² = 96 r²` elements (§4.3);
* `fold_corr_bound`, `corrLoop_ne_none`, `affOp_ne_oof`: the fold of PHASE makes at most `96 n²` corrections.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite Affine

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {δ : ι → ℤ}

/-- The block with `o` deleted, completed by an identity Cartan block at `o`. -/
def delG (A : Matrix ι ι ℤ) (o : ι) : Matrix ι ι ℤ := fun i j =>
  if i ≠ o ∧ j ≠ o then A i j else if i = j then 2 else 0

lemma gcm_delG (hA : GCM A) (o : ι) : GCM (delG A o) := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a b => ?_⟩
  · unfold delG
    by_cases h : a ≠ o ∧ a ≠ o
    · rw [if_pos h]; exact hA.diag a
    · rw [if_neg h, if_pos rfl]
  · unfold delG
    by_cases h : a ≠ o ∧ b ≠ o
    · rw [if_pos h]; exact hA.off a b hab
    · rw [if_neg h, if_neg hab]
  · unfold delG
    by_cases h : a ≠ o ∧ b ≠ o
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hA.symm]
    · have h' : ¬ (b ≠ o ∧ a ≠ o) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg h, if_neg h']
      by_cases hab : a = b
      · subst hab; rfl
      · rw [if_neg hab, if_neg (Ne.symm hab)]

lemma Q_delG (A : Matrix ι ι ℤ) (o : ι) (x : ι → ℤ) :
    Q (delG A o) x x = Q A (Function.update x o 0) (Function.update x o 0) + 2 * x o ^ 2 := by
  set x' := Function.update x o 0
  have key : ∀ i j, x i * delG A o i j * x j =
      x' i * A i j * x' j + if i = o ∧ j = o then 2 * x o ^ 2 else 0 := by
    intro i j
    unfold delG
    by_cases hi : i = o <;> by_cases hj : j = o
    · subst hi; subst hj; simp [x']; ring
    · subst hi; simp [hj, x', Ne.symm hj]
    · subst hj; simp [hi, x', Function.update_of_ne hi]
    · simp [hi, hj, x', Function.update_of_ne hi, Function.update_of_ne hj]
  unfold Q
  simp only [key, sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single o (fun i _ hi => by simp [hi]) (by simp)]
  simp

lemma posDef_delG (hA : AffData A δ) (o : ι) : PosDefZ (delG A o) := by
  intro x hx
  rw [Q_delG]
  set x' := Function.update x o 0
  by_cases hx' : x' = 0
  · have hxo : x o ≠ 0 := fun h => hx (by
      funext i; by_cases hi : i = o
      · subst hi; exact h
      · have := congrFun hx' i; simpa [x', Function.update_of_ne hi] using this)
    rw [hx']; simp [Q]; positivity
  · have := hA.proper x' hx' ⟨o, by simp [x']⟩
    nlinarith [sq_nonneg (x o)]

/-- 𝓑: positive roots below the null vector. -/
def Bset (A : Matrix ι ι ℤ) (δ : ι → ℤ) : Set (ι → ℤ) := {v | v ∈ S A ∧ ∀ i, v i ≤ δ i}

lemma Q_sub_delta (hA : AffData A δ) (u : ι → ℤ) (c : ℤ) : Q A (u - c • δ) (u - c • δ) = Q A u u := by
  rw [Q_sub_self hA.gcm, Q_smul_right, Q_smul_left, Q_smul_right, Q_delta_right hA, Q_delta_left hA]; ring

/-- **Lemma 3.1(c).** `|𝓑| ≤ 8 r²`. -/
lemma Bset_card (hA : AffData A δ) {o : ι} (ho : δ o = 1) :
    (Bset A δ).Finite ∧ (Bset A δ).ncard ≤ 8 * Fintype.card ι ^ 2 := by
  classical
  have hG := gcm_delG hA.gcm o
  have hpd := posDef_delG hA o
  set B₀ : Set (ι → ℤ) := {v | v ∈ Bset A δ ∧ v o = 0}
  set B₁ : Set (ι → ℤ) := {v | v ∈ Bset A δ ∧ v o = 1}
  have hB₀S : B₀ ⊆ S (delG A o) := by
    rintro v ⟨⟨⟨hv0, hvQ⟩, -⟩, hvo⟩
    refine ⟨hv0, ?_⟩
    rw [Q_delG, hvo]
    have : Function.update v o 0 = v := by
      funext i; by_cases hi : i = o
      · subst hi; simp [hvo]
      · simp [Function.update_of_ne hi]
    rw [this, hvQ]; ring
  have hfin₀ : B₀.Finite := (S_finite hG hpd).subset hB₀S
  have hcard₀ : B₀.ncard ≤ 4 * (Fintype.card ι - 1) ^ 2 := by
    rw [Set.ncard_eq_toFinset_card _ hfin₀]
    have := LinN.card_RS_le hG hpd (univ.erase o) hfin₀.toFinset (by
      intro v hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hv
      refine ⟨hB₀S hv, fun i hi => ?_⟩
      have : i = o := by by_contra h; exact hi (mem_erase.2 ⟨h, mem_univ i⟩)
      rw [this]; exact hv.2)
    rw [card_erase_of_mem (mem_univ o), card_univ] at this
    exact this
  have hmap : ∀ v ∈ B₁, δ - v ∈ B₀ := by
    rintro v ⟨⟨⟨hv0, hvQ⟩, hvd⟩, hvo⟩
    refine ⟨⟨⟨fun i => by have := hvd i; simp; omega, ?_⟩, fun i => by have := hv0 i; simp; omega⟩,
      by simp [ho, hvo]⟩
    have := Q_sub_delta hA (-v) (-1)
    rw [show -v - (-1 : ℤ) • δ = δ - v by funext i; simp; ring] at this
    rw [this]
    have h2 : Q A (-v) (-v) = Q A v v := by rw [Q_neg_left, Q_neg_right, neg_neg]
    rw [h2, hvQ]
  have hcard₁ : B₁.ncard ≤ B₀.ncard :=
    Set.ncard_le_ncard_of_injOn (fun v => δ - v) hmap (fun a _ b _ h => by
      have := congrArg (fun w => δ - w) h; simpa using this) hfin₀
  have hfin₁ : B₁.Finite := by
    have := Set.Finite.of_finite_image (f := fun v => δ - v) (hfin₀.subset (by
      rintro _ ⟨v, hv, rfl⟩; exact hmap v hv)) (fun a _ b _ h => by
        have := congrArg (fun w => δ - w) h; simpa using this)
    exact this
  have hunion : Bset A δ = B₀ ∪ B₁ := by
    ext v
    constructor
    · intro hv
      have h0 := hv.1.1 o
      have h1 := hv.2 o
      rw [ho] at h1
      rcases (show v o = 0 ∨ v o = 1 by omega) with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (h | h); exacts [h.1, h.1]
  rw [hunion]
  refine ⟨hfin₀.union hfin₁, (Set.ncard_union_le _ _).trans ?_⟩
  have : (Fintype.card ι - 1) ^ 2 ≤ Fintype.card ι ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  omega

/-- **Lemma 3.1(b).** Every positive root is `v + kδ` with `v ∈ 𝓑`. -/
lemma decomp (hA : AffData A δ) {o : ι} (ho : δ o = 1) {u : ι → ℤ} (hu : u ∈ S A) :
    ∃ k : ℕ, u - (k : ℤ) • δ ∈ Bset A δ := by
  classical
  set P : ℕ → Prop := fun k => ∀ i, 0 ≤ u i - (k : ℤ) * δ i
  set k := Nat.findGreatest P (u o).toNat
  have hP0 : P 0 := fun i => by simp [hu.1 i]
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨k, ⟨⟨fun i => by simpa using hPk i, by rw [Q_sub_delta hA, hu.2]⟩, fun i => ?_⟩⟩
  have hQ : Q A (u - ((k : ℤ) + 1) • δ) (u - ((k : ℤ) + 1) • δ) = 2 := by rw [Q_sub_delta hA, hu.2]
  rcases sign_coherent_aff hA hQ with h | h
  · exfalso
    by_cases hk : k + 1 ≤ (u o).toNat
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hk (fun i => by
        have := h i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; push_cast; linarith)
    · have := h o
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ho] at this
      have := hu.1 o
      omega
  · have := h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith

omit [DecidableEq ι] in
lemma evG_int (q z : ι → ℤ) : evG q z = ∑ j, z j * q j := by simp [evG]

/-- **The sum-of-squares bound of §4.3**: `‖A v‖₁ ≤ 24` for `Q(v) = 2` when the marks are `≤ 6`. -/
lemma sum_abs_gv_le (hA : AffData A δ) (hδ6 : ∀ a, δ a ≤ 6) {v : ι → ℤ} (hv : Q A v v = 2) :
    ∑ a, |∑ b, (A a b : ℚ) * v b| ≤ 24 := by
  set d : ι → ℚ := fun a => (δ a : ℚ) with hd
  have hdpos : ∀ a, 0 < d a := fun a => by simp only [hd]; exact_mod_cast hA.pos a
  have hd6 : ∀ a, d a ≤ 6 := fun a => by simp only [hd]; exact_mod_cast hδ6 a
  set cc : ι → ι → ℚ := fun a b => d a * v b - v a * d b with hcc
  have hnull : ∀ a, ∑ b, (A a b : ℚ) * d b = 0 := fun a => by
    have := hA.null a; simp only [hd]; exact_mod_cast this
  have hnull' : ∀ b, ∑ a, (A a b : ℚ) * d a = 0 := fun b => by
    rw [← hnull b]; exact sum_congr rfl fun a _ => by rw [hA.gcm.symm]
  -- step 1: `(Av)_a = (Σ_b A_ab c_ab)/d_a`
  have h1 : ∀ a, ∑ b, (A a b : ℚ) * v b = (∑ b, (A a b : ℚ) * cc a b) / d a := fun a => by
    have e : ∑ b, (A a b : ℚ) * cc a b = d a * ∑ b, (A a b : ℚ) * v b - v a * ∑ b, (A a b : ℚ) * d b := by
      simp only [hcc, mul_sub, sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact sum_congr rfl fun b _ => by ring
    rw [e, hnull a, mul_zero, sub_zero]; field_simp [(hdpos a).ne']
  have hcc0 : ∀ a, cc a a = 0 := fun a => by simp [hcc]; ring
  set w : ι → ι → ℚ := fun a b => -(A a b : ℚ) * |cc a b| with hw
  -- step 2
  have h2 : ∀ a, |∑ b, (A a b : ℚ) * v b| ≤ (∑ b, w a b) / d a := fun a => by
    rw [h1, abs_div, abs_of_pos (hdpos a)]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) (hdpos a).le
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab; simp [hw, hcc0]
    · rw [abs_mul, hw]
      have : (A a b : ℚ) ≤ 0 := by exact_mod_cast hA.gcm.off a b hab
      rw [abs_of_nonpos this]
  -- step 3: symmetrize
  set S := ∑ a, ∑ b, w a b / d a with hS
  have hwsym : ∀ a b, w a b = w b a := fun a b => by
    simp only [hw, hcc]
    rw [hA.gcm.symm, show d a * v b - v a * d b = -(d b * v a - v b * d a) by ring, abs_neg]
  have hS' : S = ∑ a, ∑ b, w a b / d b := by
    rw [hS, Finset.sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hwsym]
  -- step 4
  have hterm : ∀ a b, w a b / d a + w a b / d b ≤ 12 * (-(A a b : ℚ) * cc a b ^ 2 / (d a * d b)) :=
    fun a b => by
      by_cases hab : a = b
      · subst hab; simp [hw, hcc0]
      · have hA0 : 0 ≤ -(A a b : ℚ) := by
          have : (A a b : ℚ) ≤ 0 := by exact_mod_cast hA.gcm.off a b hab
          linarith
        have hint : cc a b = ((δ a * v b - v a * δ b : ℤ) : ℚ) := by simp [hcc, hd]
        have hsq : |cc a b| ≤ cc a b ^ 2 := by
          rw [hint]
          set m : ℤ := δ a * v b - v a * δ b
          have : |m| ≤ m ^ 2 := by
            rcases eq_or_ne m 0 with h | h
            · simp [h]
            · have : 1 ≤ |m| := Int.one_le_abs h
              nlinarith [abs_nonneg m, sq_abs m]
          exact_mod_cast this
        have hda := hdpos a; have hdb := hdpos b
        have e : w a b / d a + w a b / d b = -(A a b : ℚ) * |cc a b| * (d a + d b) / (d a * d b) := by
          simp only [hw]; field_simp; ring
        rw [e, show 12 * (-(A a b : ℚ) * cc a b ^ 2 / (d a * d b)) =
          -(A a b : ℚ) * (12 * cc a b ^ 2) / (d a * d b) by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : |cc a b| * (d a + d b) ≤ 12 * cc a b ^ 2 := by
          have : |cc a b| * (d a + d b) ≤ |cc a b| * 12 :=
            mul_le_mul_of_nonneg_left (by linarith [hd6 a, hd6 b]) (abs_nonneg _)
          linarith
        calc -(A a b : ℚ) * |cc a b| * (d a + d b) = -(A a b : ℚ) * (|cc a b| * (d a + d b)) := by ring
          _ ≤ -(A a b : ℚ) * (12 * cc a b ^ 2) := mul_le_mul_of_nonneg_left h1 hA0
  -- step 5: the sum of squares
  have h5 : ∑ a, ∑ b, -(A a b : ℚ) * cc a b ^ 2 / (d a * d b) = 4 := by
    have key : ∀ a b, -(A a b : ℚ) * cc a b ^ 2 / (d a * d b) =
        -(A a b : ℚ) * (d a / d b) * (v b : ℚ) ^ 2 + 2 * ((v a : ℚ) * A a b * v b) +
          -(A a b : ℚ) * (d b / d a) * (v a : ℚ) ^ 2 := fun a b => by
      have := hdpos a; have := hdpos b
      simp only [hcc]; field_simp; ring
    simp only [key, sum_add_distrib]
    have t1 : ∑ a, ∑ b, -(A a b : ℚ) * (d a / d b) * (v b : ℚ) ^ 2 = 0 := by
      rw [Finset.sum_comm]
      refine sum_eq_zero fun b _ => ?_
      have : ∑ a, -(A a b : ℚ) * (d a / d b) * (v b : ℚ) ^ 2 =
          -((v b : ℚ) ^ 2 / d b) * ∑ a, (A a b : ℚ) * d a := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun a _ => by ring
      rw [this, hnull' b, mul_zero]
    have t3 : ∑ a, ∑ b, -(A a b : ℚ) * (d b / d a) * (v a : ℚ) ^ 2 = 0 := by
      refine sum_eq_zero fun a _ => ?_
      have : ∑ b, -(A a b : ℚ) * (d b / d a) * (v a : ℚ) ^ 2 =
          -((v a : ℚ) ^ 2 / d a) * ∑ b, (A a b : ℚ) * d b := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [this, hnull a, mul_zero]
    have t2 : ∑ a, ∑ b, 2 * ((v a : ℚ) * A a b * v b) = 4 := by
      have hq : ((Q A v v : ℤ) : ℚ) = 2 := by rw [hv]; norm_num
      unfold Q at hq; push_cast at hq
      simp only [← Finset.mul_sum]; rw [hq]; norm_num
    rw [t1, t2, t3]; ring
  have hsum : 2 * S ≤ 48 := by
    have : 2 * S = ∑ a, ∑ b, (w a b / d a + w a b / d b) := by
      rw [two_mul]; nth_rewrite 2 [hS']; rw [hS, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by rw [← sum_add_distrib]
    rw [this]
    calc ∑ a, ∑ b, (w a b / d a + w a b / d b) ≤ ∑ a, ∑ b, 12 * (-(A a b : ℚ) * cc a b ^ 2 / (d a * d b)) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b
      _ = 12 * ∑ a, ∑ b, -(A a b : ℚ) * cc a b ^ 2 / (d a * d b) := by simp only [Finset.mul_sum]
      _ = 48 := by rw [h5]; norm_num
  calc ∑ a, |∑ b, (A a b : ℚ) * v b| ≤ ∑ a, (∑ b, w a b) / d a := sum_le_sum fun a _ => h2 a
    _ = S := by rw [hS]; exact sum_congr rfl fun a _ => by rw [Finset.sum_div]
    _ ≤ 24 := by linarith

/-- **§4.3**: `evG q v ≤ 12 L` for every positive root `v` when `q = A z − L e_o`, `‖z‖_∞ ≤ L/2`, marks `≤ 6`. -/
lemma evG_le_of_z12 (hA : AffData A δ) (hδ6 : ∀ a, δ a ≤ 6) {o : ι} {q : ι → ℤ} {L : ℤ} (hL : 0 < L)
    (z : ι → ℚ) (hz : ∀ b, |z b| ≤ (L : ℚ) / 2)
    (hq : ∀ a, (q a : ℚ) = ∑ b, (A a b : ℚ) * z b - if a = o then (L : ℚ) else 0)
    {v : ι → ℤ} (hv : v ∈ S A) : evG q v ≤ 12 * L := by
  rw [evG_int]
  have key : ((∑ j, v j * q j : ℤ) : ℚ) ≤ ((12 * L : ℤ) : ℚ) := by
    push_cast
    have e1 : ∑ j, (v j : ℚ) * q j = ∑ b, z b * (∑ a, (A b a : ℚ) * v a) - L * v o := by
      simp only [hq, mul_sub, sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hA.gcm.symm]; ring
      · simp [Finset.sum_ite_eq', mul_comm]
    rw [e1]
    have hvo : (0 : ℚ) ≤ L * v o := by have := hv.1 o; positivity
    have e2 : ∑ b, z b * (∑ a, (A b a : ℚ) * v a) ≤ ∑ b, (L : ℚ) / 2 * |∑ a, (A b a : ℚ) * v a| :=
      sum_le_sum fun b _ => by
        calc z b * (∑ a, (A b a : ℚ) * v a) ≤ |z b * (∑ a, (A b a : ℚ) * v a)| := le_abs_self _
          _ = |z b| * |(∑ a, (A b a : ℚ) * v a)| := abs_mul _ _
          _ ≤ (L : ℚ) / 2 * |∑ a, (A b a : ℚ) * v a| := mul_le_mul_of_nonneg_right (hz b) (abs_nonneg _)
    have e3 := sum_abs_gv_le hA hδ6 hv.2
    have hL2 : (0 : ℚ) ≤ (L : ℚ) / 2 := by positivity
    have e4 : ∑ b, (L : ℚ) / 2 * |∑ a, (A b a : ℚ) * v a| ≤ (L : ℚ) / 2 * 24 := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left e3 hL2
    linarith
  exact_mod_cast key

/-- **§4.3.** The positive set of a rounded functional has at most `96 r²` elements. -/
theorem Nset_fold_bound (hA : AffData A δ) (hδ6 : ∀ a, δ a ≤ 6) {o : ι} (ho : δ o = 1) {q : ι → ℤ} {L : ℤ}
    (hL : 0 < L) (hlev : evG q δ = -L) (z : ι → ℚ) (hz : ∀ b, |z b| ≤ (L : ℚ) / 2)
    (hq : ∀ a, (q a : ℚ) = ∑ b, (A a b : ℚ) * z b - if a = o then (L : ℚ) else 0) :
    (Nset A q).Finite ∧ (Nset A q).ncard ≤ 12 * (8 * Fintype.card ι ^ 2) := by
  classical
  obtain ⟨hBfin, hBcard⟩ := Bset_card hA ho
  set K := 12
  set T : Finset (ι → ℤ) := (hBfin.toFinset ×ˢ range K).image fun p => p.1 + (p.2 : ℤ) • δ
  have hsub : Nset A q ⊆ ↑T := by
    intro u hu
    obtain ⟨k, hk⟩ := decomp hA ho hu.1
    have hev : evG q u = evG q (u - (k : ℤ) • δ) + (k : ℤ) * (-L) := by
      rw [evG_sub, evG_smul, hlev, smul_eq_mul]; ring
    have hle := evG_le_of_z12 hA hδ6 hL z hz hq hk.1
    have hpos := hu.2
    have hkK : k < K := by
      by_contra hge
      push Not at hge
      have : (12 : ℤ) ≤ k := by exact_mod_cast hge
      nlinarith
    simp only [T, coe_image, coe_product, Set.mem_image, Set.mem_prod, Finset.mem_coe,
      Set.Finite.mem_toFinset, mem_range, Prod.exists]
    exact ⟨_, k, ⟨hk, hkK⟩, by simp⟩
  refine ⟨(T.finite_toSet).subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine card_image_le.trans ?_
  rw [card_product, card_range, ← Set.ncard_eq_toFinset_card _ hBfin]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hBcard

end General

/-! ### The rounded fold of PHASE -/

section Fold

variable {n : ℕ} {c : Ctx n}

lemma sum_coe_sub {R : Type*} [AddCommMonoid R] (C : Finset (Fin n)) (f : Fin n → R)
    (hf : ∀ i, i ∉ C → f i = 0) : ∑ i, f i = ∑ a : C, f a := by
  rw [Finset.sum_coe_sort C f]; exact (Finset.sum_subset (subset_univ C) fun i _ hi => hf i hi).symm

lemma sum_get_eq {R : Type*} [AddCommMonoid R] (F : List (Fin n)) (hF : F.Nodup) (f : Fin n → R)
    (hf : ∀ l, l ∉ F → f l = 0) : ∑ l, f l = ∑ a : Fin F.length, f (F.get a) := by
  classical
  have hinj := List.nodup_iff_injective_get.1 hF
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  refine (Finset.sum_subset (subset_univ _) fun l _ hl => hf l fun hlF => hl ?_).symm
  obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hlF
  exact mem_image_of_mem _ (mem_univ a)

lemma push_get {R : Type*} [AddCommMonoid R] (F : List (Fin n)) (hF : F.Nodup) (g : Fin F.length → R)
    (a : Fin F.length) : (∑ a', if F.get a' = F.get a then g a' else 0) = g a := by
  have hinj := List.nodup_iff_injective_get.1 hF
  rw [Finset.sum_eq_single a (fun a' _ ha' => by rw [if_neg (fun h => ha' (hinj h))]) (by simp)]
  simp

lemma push_out {R : Type*} [AddCommMonoid R] (F : List (Fin n)) (g : Fin F.length → R) {l : Fin n}
    (hl : l ∉ F) : (∑ a', if F.get a' = l then g a' else 0) = 0 :=
  sum_eq_zero fun a' _ => by rw [if_neg (fun (h : F.get a' = l) => hl (h ▸ List.get_mem F a'))]

lemma find_get (F : List (Fin n)) (hF : F.Nodup) (a : Fin F.length) :
    (List.finRange F.length).find? (fun a' => decide (F.get a' = F.get a)) = some a := by
  rcases h : (List.finRange F.length).find? (fun a' => decide (F.get a' = F.get a)) with _ | a'
  · have := List.find?_eq_none.1 h a (List.mem_finRange a); simp at this
  · have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [List.nodup_iff_injective_get.1 hF this]

lemma find_none (F : List (Fin n)) {l : Fin n} (hl : l ∉ F) :
    (List.finRange F.length).find? (fun a' => decide (F.get a' = l)) = none := by
  rw [List.find?_eq_none]; intro a _
  simp only [decide_eq_true_eq]
  exact fun h => hl (h ▸ List.get_mem F a)

lemma chk_ne_oof (c : Ctx n) (W : Vec n) : c.chk W ≠ .oof := by
  unfold Ctx.chk; split <;> simp

lemma abs_sub_round (x : ℚ) {L : ℚ} (hL : 0 < L) : |x - L * (roundQ (x / L) : ℚ)| ≤ L / 2 := by
  unfold roundQ
  have h1 := Int.floor_le (x / L + 1 / 2)
  have h2 := Int.lt_floor_add_one (x / L + 1 / 2)
  have e : x - L * (⌊x / L + 1 / 2⌋ : ℚ) = L * (x / L - ⌊x / L + 1 / 2⌋) := by field_simp
  rw [e, abs_mul, abs_of_pos hL]
  have : |x / L - ⌊x / L + 1 / 2⌋| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  nlinarith

/-- An affine block on `Fin n` (via `gcmOn`) is an `AffData` on the subtype. -/
lemma affData_of_affB (hc : CtxOK c) {A C : Finset (Fin n)} {d : Vec n} (hCA : C ⊆ A)
    (hAS : ∀ l ∈ A, c.inS l) (hAB : AffB (gcmOn c.G A) C d) : AffData (GJ c C) (fun a => d a) := by
  have hM := gcm_gcmOn c.gsym (fun l _ => hc.diag l) (hc.obtA hAS)
  have hGJM : ∀ a b : C, GJ c C a b = gcmOn c.G A a b := fun a b => by
    simp [GJ, gcmOn, hCA a.2, hCA b.2]
  have hsupp : ∀ x : C → ℤ, ∀ l, l ∉ C → extC C x l = 0 := fun x l hl => by simp [extC, hl]
  have hQ : ∀ x : C → ℤ, Q (GJ c C) x x = Q (gcmOn c.G A) (extC C x) (extC C x) := fun x => by
    rw [Q_GJ, Q_gcmOn c.G A (fun l hl => hsupp x l (fun h => hl (hCA h)))]
  refine ⟨hc.gcmJ (fun l hl => hAS l (hCA hl)), fun x => by rw [hQ]; exact hAB.psd _ (hsupp x),
    fun a => hAB.pos a a.2, fun a => ?_, fun x hx ⟨i, hi⟩ => ?_⟩
  · have := hAB.null a a.2
    unfold gv at this
    rw [sum_coe_sub C _ (fun l hl => by rw [hAB.supp l hl, mul_zero])] at this
    rw [← this]; exact sum_congr rfl fun m _ => by rw [hGJM]
  · rw [hQ]
    rcases (hAB.psd _ (hsupp x)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hnull := rowsum_zero_of_psd hM hAB.psd (hsupp x) h.symm
      obtain ⟨m, hm⟩ := hAB.gen _ (hsupp x) hnull
      have h1 := congrFun hm i
      have hxi : extC C x i = x i := by simp [extC, i.2]
      rw [hxi, hi] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have hdi := hAB.pos i i.2
      have hm0 : m = 0 := by
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · omega
      apply hx; funext a
      have := congrFun hm a
      have hxa : extC C x a = x a := by simp [extC, a.2]
      rw [hxa, hm0] at this; simpa using this

lemma exists_mark_one {G : Mat n} (hG : GCM G) {C : Finset (Fin n)} {d : Vec n} (hAB : AffB G C d)
    (hne : C.Nonempty) : ∃ o ∈ C, d o = 1 := by
  obtain ⟨Y, hY, σ, -, hd⟩ := AffClass.affB_classify hG hAB hne
  obtain ⟨i, hi⟩ := AffClass.AffFamily.exists_delta_eq_one hY
  exact ⟨AffClass.emb C (σ i), AffClass.emb_mem C _, by rw [hd, Equiv.symm_apply_apply, hi]⟩

lemma node1_spec {C : Finset (Fin n)} {d : Vec n} (h : ∃ o ∈ C, d o = 1) :
    c.node1 C d ∈ C ∧ d (c.node1 C d) = 1 := by
  unfold Ctx.node1
  obtain ⟨o, ho, hdo⟩ := h
  rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (d l = 1)) with _ | o'
  · have := List.find?_eq_none.1 hf o (List.mem_finRange o); simp [ho, hdo] at this
  · have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this

lemma mem_delList {C : Finset (Fin n)} {d : Vec n} {l : Fin n} :
    l ∈ c.delList C d ↔ l ∈ C ∧ l ≠ c.node1 C d := by
  simp [Ctx.delList]

lemma delList_nodup {C : Finset (Fin n)} {d : Vec n} : (c.delList C d).Nodup :=
  (List.nodup_finRange n).filter _

/-- **The correction count (§4.3).** At a fold, the corrections start from a functional whose positive set has
at most `96 n²` elements. -/
theorem fold_corr_bound (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hgi : GI c A b)
    (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) {W : Vec n}
    (hL : 0 < c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W) :
    (Nset (GJ c (comp c.G A j))
      (qW c (comp c.G A j) (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W))).Finite ∧
    (Nset (GJ c (comp c.G A j))
      (qW c (comp c.G A j) (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W))).ncard ≤
      96 * n ^ 2 := by
  classical
  set C := comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  set L := c.lev C d W with hLdef
  have hCA : C ⊆ A := comp_subset _ _ hj
  have hAS := hgi.ok.inS
  have hob := hc.obtA hAS
  have hM := gcm_gcmOn c.gsym (fun l _ => hc.diag l) hob
  have hAB : AffB (gcmOn c.G A) C d :=
    affine_marks c.gsym hc.diag hob hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  have hAD := affData_of_affB hc hCA hAS hAB
  have hCne : C.Nonempty := ⟨j, self_mem_comp _ _ _⟩
  obtain ⟨ho, hdo⟩ := node1_spec (c := c) (exists_mark_one hM hAB hCne)
  set o := c.node1 C d with hodef
  set F := c.delList C d with hFdef
  have hFnd : F.Nodup := delList_nodup
  have hmemF : ∀ l, l ∈ F ↔ l ∈ C ∧ l ≠ o := fun l => mem_delList
  -- `G d = 0` on `C`
  have hGd : ∀ a ∈ C, ∑ l, d l * c.G l a = 0 := fun a ha => by
    have := hAB.null a ha
    rw [gv_gcmOn c.G A (fun l hl => hAB.supp l (fun h => hl (hCA h))) (hCA ha)] at this
    unfold gb at this
    rw [← this]; exact sum_congr rfl fun l _ => by rw [c.gsym]; ring
  set k := F.length
  set Mq : Fin k → Fin k → ℚ := fun a b => (c.G (F.get a) (F.get b) : ℚ)
  set r : Fin k → ℚ := fun a => (c.p W (F.get a) : ℚ)
  set w := Affine.gsolve k Mq r
  have hinj : Inj Mq := by
    intro x hx
    set D : ℕ := ∏ j, (x j).den with hD
    have hDpos : 0 < D := Finset.prod_pos fun j _ => (x j).den_pos
    have hint : ∀ j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x j := by
      intro j
      have hd : (x j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨c', hc'⟩ := hd
      refine ⟨(x j).num * c', ?_⟩
      rw [hc']; push_cast
      rw [show ((x j).den : ℚ) * c' * x j = c' * ((x j).den * x j) by ring, Rat.den_mul_eq_num]; ring
    choose y hy using hint
    have hrow : ∀ a, ∑ b : Fin k, c.G (F.get a) (F.get b) * y b = 0 := fun a => by
      have h1 := hx a
      have h2 : ((∑ b : Fin k, c.G (F.get a) (F.get b) * y b : ℤ) : ℚ) = (D : ℚ) * ∑ b, Mq a b * x b := by
        push_cast; rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by rw [hy b]; simp only [Mq]; ring
      rw [h1, mul_zero] at h2
      exact_mod_cast h2
    set X : Vec n := fun l => ∑ a : Fin k, if F.get a = l then y a else 0
    have hXget : ∀ a, X (F.get a) = y a := fun a => push_get F hFnd y a
    have hXout : ∀ l, l ∉ F → X l = 0 := fun l hl => push_out F y hl
    have hQ0 : Q c.G X X = 0 := by
      unfold Q
      rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
      refine sum_eq_zero fun a _ => ?_
      rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
      simp only [hXget, mul_assoc, ← Finset.mul_sum]
      rw [hrow a, mul_zero]
    set x' : C → ℤ := fun a => X a
    have hext : extC C x' = X := funext fun l => by
      by_cases hl : l ∈ C
      · simp [extC, hl, x']
      · simp only [extC, hl, dite_false]
        exact (hXout l (fun h => hl ((hmemF l).1 h).1)).symm
    have hQ' : Q (GJ c C) x' x' = 0 := by rw [Q_GJ, hext, hQ0]
    have hx'0 : x' = 0 := by
      by_contra hne
      have := hAD.proper x' hne ⟨⟨o, ho⟩, hXout o (fun h => ((hmemF o).1 h).2 rfl)⟩
      omega
    funext b
    have h1 : X (F.get b) = 0 := by
      have := congrFun hx'0 ⟨F.get b, ((hmemF _).1 (List.get_mem F b)).1⟩
      simpa [x'] using this
    rw [hXget] at h1
    have := hy b
    rw [h1] at this
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    simp only [Int.cast_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hD0
  have hw : ∀ a, ∑ b, Mq a b * w b = r a := gsolve_spec k Mq r hinj
  -- the rounded coefficients
  have hf_get : ∀ a : Fin k, c.fvec C d W (F.get a) = roundQ (w a / (L : ℚ)) := fun a => by
    simp only [Ctx.fvec]
    rw [find_get F hFnd a]
  have hf_out : ∀ l, l ∉ F → c.fvec C d W l = 0 := fun l hl => by
    simp only [Ctx.fvec]
    rw [find_none F hl]
  set f := c.fvec C d W
  -- the error vector `z`
  set z : Fin n → ℚ := fun l => ∑ a : Fin k, if F.get a = l then (w a - L * (roundQ (w a / L) : ℚ)) else 0
  have hzget : ∀ a, z (F.get a) = w a - L * (f (F.get a) : ℚ) := fun a => by
    rw [hf_get]; exact push_get F hFnd _ a
  have hzout : ∀ l, l ∉ F → z l = 0 := fun l hl => push_out F _ hl
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hzabs : ∀ l, |z l| ≤ (L : ℚ) / 2 := fun l => by
    by_cases hl : l ∈ F
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hl
      rw [hzget, hf_get]; exact abs_sub_round _ hLq
    · rw [hzout l hl]; simp; positivity
  -- the starting functional of the corrections
  set q0 : Fin n → ℤ := fun a => c.p (W + c.foldT C d W) a
  obtain ⟨cc, hcc⟩ : ∃ cc : ℤ, c.foldT C d W = L • f + cc • d := ⟨_, rfl⟩
  have hq1 : ∀ a ∈ C, q0 a = c.p W a - L * ∑ l, f l * c.G l a := fun a ha => by
    simp only [q0]
    rw [hcc, p_add]
    have h1 : ∑ l, (L • f + cc • d) l * c.G l a = L * ∑ l, f l * c.G l a + cc * ∑ l, d l * c.G l a := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [h1, hGd a ha]; ring
  have hGdC : ∀ l ∈ C, ∑ a ∈ C, c.G l a * d a = 0 := fun l hl => by
    have := hGd l hl
    rw [← sum_subset (subset_univ C) (fun x _ hx => by rw [hAB.supp x hx, zero_mul])] at this
    rw [← this]; exact sum_congr rfl fun x _ => by rw [c.gsym]; ring
  have hq2 : ∀ a ∈ F, (q0 a : ℚ) = ∑ l, (c.G a l : ℚ) * z l := fun a ha => by
    obtain ⟨ia, rfl⟩ := List.mem_iff_get.1 ha
    have haC := ((hmemF _).1 ha).1
    rw [hq1 _ haC]
    rw [sum_get_eq F hFnd (fun l => (c.G (F.get ia) l : ℚ) * z l) (fun l hl => by
      simp only; rw [hzout l hl, mul_zero])]
    simp only [hzget, mul_sub, sum_sub_distrib]
    have e1 : ∑ x : Fin k, (c.G (F.get ia) (F.get x) : ℚ) * w x = c.p W (F.get ia) := hw ia
    have e2 : ∑ x : Fin k, (c.G (F.get ia) (F.get x) : ℚ) * (L * (f (F.get x) : ℚ)) =
        L * ∑ l, (f l : ℚ) * c.G l (F.get ia) := by
      rw [sum_get_eq F hFnd (fun l => (f l : ℚ) * c.G l (F.get ia)) (fun l hl => by
        simp only; rw [hf_out l hl]; simp)]
      rw [Finset.mul_sum]; exact sum_congr rfl fun x _ => by rw [c.gsym]; ring
    rw [e1, e2]; push_cast; ring
  have hq3 : ∑ a ∈ C, d a * q0 a = -L := by
    have e : ∀ a ∈ C, d a * q0 a = d a * c.p W a - L * ∑ l, f l * (c.G l a * d a) := fun a ha => by
      rw [hq1 a ha, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have e1 : ∑ a ∈ C, d a * c.p W a = -L := by simp only [hLdef, Ctx.lev]; ring
    have e2 : ∑ l, ∑ a ∈ C, f l * (c.G l a * d a) = 0 := sum_eq_zero fun l _ => by
      rw [← Finset.mul_sum]
      by_cases hl : l ∈ F
      · rw [hGdC l ((hmemF l).1 hl).1, mul_zero]
      · rw [hf_out l hl, zero_mul]
    rw [e1, e2]; ring
  have hq4 : ∑ a ∈ C, (d a : ℚ) * ∑ l, (c.G a l : ℚ) * z l = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ F
    · have := hGdC l ((hmemF l).1 hl).1
      have h' : ∑ a ∈ C, (d a : ℚ) * ((c.G a l : ℚ) * z l) = (∑ a ∈ C, c.G l a * d a : ℤ) * z l := by
        push_cast; rw [Finset.sum_mul]; exact sum_congr rfl fun a _ => by rw [c.gsym]; ring
      rw [h', this]; simp
    · simp [hzout l hl]
  have hq5 : (q0 o : ℚ) = ∑ l, (c.G o l : ℚ) * z l - L := by
    have h3 : ∑ a ∈ C, (d a : ℚ) * q0 a = -L := by exact_mod_cast hq3
    rw [← add_sum_erase _ _ ho] at h3 hq4
    have e : ∑ a ∈ C.erase o, (d a : ℚ) * q0 a = ∑ a ∈ C.erase o, (d a : ℚ) * ∑ l, (c.G a l : ℚ) * z l :=
      sum_congr rfl fun a ha => by
        rw [hq2 a ((hmemF a).2 ⟨mem_of_mem_erase ha, ne_of_mem_erase ha⟩)]
    rw [e, hdo] at h3
    rw [hdo] at hq4
    push_cast at h3 hq4
    linarith
  -- transfer to the subtype
  set q' : C → ℤ := qW c C (W + c.foldT C d W)
  set z' : C → ℚ := fun a => z a
  have hzC : ∀ l, l ∉ C → z l = 0 := fun l hl => hzout l (fun h => hl ((hmemF l).1 h).1)
  have hq' : ∀ a : C, (q' a : ℚ) = ∑ b : C, (GJ c C a b : ℚ) * z' b - if a = ⟨o, ho⟩ then (L : ℚ) else 0 := by
    intro a
    have hs : ∑ b : C, (GJ c C a b : ℚ) * z' b = ∑ l, (c.G a l : ℚ) * z l :=
      (sum_coe_sub C (fun l => (c.G a l : ℚ) * z l) (fun l hl => by simp only; rw [hzC l hl, mul_zero])).symm
    rw [hs]
    by_cases hao : a = ⟨o, ho⟩
    · rw [if_pos hao, hao]; exact hq5
    · rw [if_neg hao, sub_zero]
      have hao' : (a : Fin n) ≠ o := fun h => hao (Subtype.ext h)
      exact hq2 a ((hmemF a).2 ⟨a.2, hao'⟩)
  have hlev : evG q' (fun a => d a) = -L := by
    rw [evG_int]
    rw [← hq3, ← Finset.sum_coe_sort C]
    rfl
  have hδ6 : ∀ a : C, d a ≤ 6 := fun a => (AffClass.affB_bound hM hAB hCne).2 a
  obtain ⟨hfin, hcard⟩ := Nset_fold_bound hAD hδ6 (o := ⟨o, ho⟩) hdo hL hlev z' (fun b => hzabs b) hq'
  refine ⟨hfin, hcard.trans ?_⟩
  have hCn : C.card ≤ n := (card_le_univ _).trans (by simp)
  have hc2 : Fintype.card C ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by rw [Fintype.card_coe]; exact hCn) 2
  omega

/-- **Corrections**: no exhaustion of fuel while the positive set is smaller than the fuel. -/
lemma corrLoop_ne_none {C : Finset (Fin n)} {δ : C → ℤ} (hA : AffData (GJ c C) δ) :
    ∀ (k : ℕ) (W : Vec n), (Nset (GJ c C) (qW c C W)).Finite → (Nset (GJ c C) (qW c C W)).ncard < k →
      c.corrLoop C k W ≠ none
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, W, hfin, hk => by
    unfold Ctx.corrLoop
    split
    · simp
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      have hq : 0 < qW c C W ⟨l, hl'.1⟩ := hl'.2
      have hfin' := (Nset_fire_finite_iff hA hq).2 hfin
      have hcard := Nset_fire_ncard hA hq hfin
      rw [← qW_fire c C W hl'.1 c.gsym] at hfin' hcard
      exact corrLoop_ne_none hA k _ hfin' (by omega)

/-- **The affine operation never runs out of fuel** when `96 n² < fc`. -/
theorem affOp_ne_oof (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hgi : GI c A b)
    (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) {fc : ℕ} (hfc : 96 * n ^ 2 < fc)
    (W : Vec n) : c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) fc W ≠ .oof := by
  unfold Ctx.affOp
  split_ifs with h0 hL
  · simp
  · have hAB : AffB (gcmOn c.G A) (comp c.G A j) (Ctx.marks (comp c.G A j) b) :=
      affine_marks c.gsym hc.diag (hc.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
    have hAD := affData_of_affB hc (comp_subset _ _ hj) hgi.ok.inS hAB
    obtain ⟨hfin, hcard⟩ := fold_corr_bound hc hgi hj haff hL
    have := corrLoop_ne_none hAD fc _ hfin (by omega)
    rcases hcl : c.corrLoop (comp c.G A j) fc (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W)
      with _ | W'
    · exact absurd hcl this
    · exact chk_ne_oof c W'
  · exact chk_ne_oof c _

end Fold

end QuiverMutation.SimpleDesc.Phase
