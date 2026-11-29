import Mathlib

/-!
# The charging argument of Conjecture UG (round 9)

The height-bounded numbers game on an integer matrix `A` with `A i i = 2` and `A i j ≤ 0` for `i ≠ j`:
firing a node `j` with position `p j > 0` replaces `p` by `fire A p j`, `i ↦ p i - A i j * p j`.

A *witness* is a set `K` of nodes with an integer vector `v`, `1 ≤ v i ≤ M` on `K`, such that every column
of `A` indexed by `K` has `∑_{i ∈ K} v i * A i j ≤ -1`. The charging scalar is `L p = ∑_{i ∈ K} v i * p i`.

* `L_fire_ge`, `L_fire_ge_add`: `L` never decreases at a legal firing, and grows by at least the fired
  value at a firing in `K`.
-/

namespace QuiverMutation

namespace UGCharge

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Firing node `j`: `p i ↦ p i - A i j * p j` (so `p j ↦ -p j` when `A j j = 2`). -/
def fire (A : Matrix (ι) (ι) ℤ) (p : ι → ℤ) (j : ι) : ι → ℤ :=
  fun i => p i - A i j * p j

/-- The charging scalar of a witness `(K, v)`. -/
def L (K : Finset (ι)) (v : ι → ℤ) (p : ι → ℤ) : ℤ :=
  ∑ i ∈ K, v i * p i

lemma L_fire (A : Matrix (ι) (ι) ℤ) (K : Finset (ι)) (v p : ι → ℤ) (j : ι) :
    L K v (fire A p j) = L K v p - p j * ∑ i ∈ K, v i * A i j := by
  simp only [L, fire, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Hypotheses on the matrix: nonpositive off the diagonal. -/
def OffNonpos (A : Matrix (ι) (ι) ℤ) : Prop := ∀ i j, i ≠ j → A i j ≤ 0

/-- A witness: `1 ≤ v i ≤ M` on `K`, and `∑_{i ∈ K} v i * A i j ≤ -1` for `j ∈ K`. -/
structure Witness (A : Matrix (ι) (ι) ℤ) (K : Finset (ι)) (v : ι → ℤ) (M : ℤ) :
    Prop where
  pos : ∀ i ∈ K, 1 ≤ v i
  le : ∀ i ∈ K, v i ≤ M
  col : ∀ j ∈ K, ∑ i ∈ K, v i * A i j ≤ -1

lemma col_nonpos {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) {K : Finset (ι)}
    {v : ι → ℤ} {M : ℤ} (hW : Witness A K v M) (j : ι) :
    ∑ i ∈ K, v i * A i j ≤ 0 := by
  by_cases hj : j ∈ K
  · linarith [hW.col j hj]
  · refine Finset.sum_nonpos fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hW.pos i hi]) (hA i j hij)

/-- `L` never decreases at a legal firing. -/
lemma L_fire_ge {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) {K : Finset (ι)}
    {v : ι → ℤ} {M : ℤ} (hW : Witness A K v M) {p : ι → ℤ} {j : ι} (hp : 0 < p j) :
    L K v p ≤ L K v (fire A p j) := by
  rw [L_fire]
  have := col_nonpos hA hW j
  nlinarith

/-- At a legal firing of a node of `K`, `L` grows by at least the fired value. -/
lemma L_fire_ge_add {A : Matrix (ι) (ι) ℤ} {K : Finset (ι)}
    {v : ι → ℤ} {M : ℤ} (hW : Witness A K v M) {p : ι → ℤ} {j : ι} (hj : j ∈ K)
    (hp : 0 < p j) : L K v p + p j ≤ L K v (fire A p j) := by
  rw [L_fire]
  have := hW.col j hj
  nlinarith

/-! ### Plays -/

/-- A play on `[s, e)`: `p (t+1) = fire A (p t) (j t)` with `p t (j t) > 0`. -/
structure Play (A : Matrix (ι) (ι) ℤ) (p : ℕ → ι → ℤ) (j : ℕ → ι) (s e : ℕ) : Prop where
  step : ∀ t, s ≤ t → t < e → p (t + 1) = fire A (p t) (j t)
  legal : ∀ t, s ≤ t → t < e → 0 < p t (j t)

lemma Play.mono {A : Matrix (ι) (ι) ℤ} {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e s' e' : ℕ}
    (h : Play A p j s e) (hs : s ≤ s') (he : e' ≤ e) : Play A p j s' e' :=
  ⟨fun t h1 h2 => h.step t (hs.trans h1) (lt_of_lt_of_le h2 he),
   fun t h1 h2 => h.legal t (hs.trans h1) (lt_of_lt_of_le h2 he)⟩

/-- The sum of the values fired at node `i` during `[s, e)`. -/
def Dn (p : ℕ → ι → ℤ) (j : ℕ → ι) (i : ι) (s e : ℕ) : ℤ :=
  ∑ t ∈ (Finset.Ico s e).filter (fun t => j t = i), p t (j t)

/-- The sum of the values fired at nodes of `K` during `[s, e)`. -/
def DK (p : ℕ → ι → ℤ) (j : ℕ → ι) (K : Finset (ι)) (s e : ℕ) : ℤ :=
  ∑ i ∈ K, Dn p j i s e

lemma Ico_succ_right' {s e : ℕ} (h : s ≤ e) : Finset.Ico s (e + 1) = insert e (Finset.Ico s e) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

lemma Ico_left' {s e : ℕ} (h : s < e) : Finset.Ico s e = insert s (Finset.Ico (s + 1) e) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

lemma Dn_succ (p : ℕ → ι → ℤ) (j : ℕ → ι) (i : ι) {s e : ℕ} (h : s ≤ e) :
    Dn p j i s (e + 1) = Dn p j i s e + if j e = i then p e (j e) else 0 := by
  unfold Dn
  rw [Ico_succ_right' h, Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.sum_insert (by simp)]; ring
  · simp

lemma Dn_left (p : ℕ → ι → ℤ) (j : ℕ → ι) (i : ι) {s e : ℕ} (h : s < e) :
    Dn p j i s e = (if j s = i then p s (j s) else 0) + Dn p j i (s + 1) e := by
  unfold Dn
  rw [Ico_left' h, Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.sum_insert (by simp)]
  · simp

lemma Dn_nonneg {A : Matrix (ι) (ι) ℤ} {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e : ℕ}
    (h : Play A p j s e) (i : ι) : 0 ≤ Dn p j i s e :=
  Finset.sum_nonneg fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    exact (h.legal t ht.1.1 ht.1.2).le

lemma DK_succ (p : ℕ → ι → ℤ) (j : ℕ → ι) (K : Finset (ι)) {s e : ℕ} (h : s ≤ e) :
    DK p j K s (e + 1) = DK p j K s e + if j e ∈ K then p e (j e) else 0 := by
  unfold DK
  simp only [Dn_succ p j _ h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq]

/-- `L` grows by at least the value fired in `K`. -/
lemma L_gain {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) {K : Finset (ι)}
    {v : ι → ℤ} {M : ℤ} (hW : Witness A K v M) {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e : ℕ}
    (h : Play A p j s e) (hse : s ≤ e) : L K v (p s) + DK p j K s e ≤ L K v (p e) := by
  induction e, hse using Nat.le_induction with
  | base => simp [DK, Dn]
  | succ e hse ih =>
    have ih := ih (h.mono le_rfl (Nat.le_succ e))
    rw [DK_succ p j K hse, h.step e hse (Nat.lt_succ_self e)]
    have hl := h.legal e hse (Nat.lt_succ_self e)
    split_ifs with hj
    · linarith [L_fire_ge_add hW hj hl]
    · linarith [L_fire_ge hA hW hl]

/-- A node's position only increases while it is not fired. -/
lemma pos_step_ge {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) {p : ι → ℤ} {i j : ι}
    (hij : j ≠ i) (hp : 0 < p j) : p i ≤ fire A p j i := by
  have := hA i j (Ne.symm hij)
  simp only [fire]
  nlinarith

/-- Before the first firing of `i`: `p s i` is at most the value fired at `i` in `[s, e)`. -/
lemma pos_le_Dn {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) {p : ℕ → ι → ℤ}
    {j : ℕ → ι} (i : ι) : ∀ (n s e : ℕ), e = s + n → Play A p j s e →
    (∃ t, s ≤ t ∧ t < e ∧ j t = i) → p s i ≤ Dn p j i s e := by
  intro n
  induction n with
  | zero =>
    rintro s e rfl _ ⟨t, h1, h2, -⟩
    omega
  | succ n ih =>
    rintro s e rfl h ⟨t, h1, h2, ht⟩
    have hse : s < s + (n + 1) := by omega
    rw [Dn_left p j i hse]
    by_cases hj : j s = i
    · rw [if_pos hj]
      have := Dn_nonneg (h.mono (Nat.le_succ s) le_rfl) i
      have hps : p s i = p s (j s) := by rw [hj]
      linarith
    · rw [if_neg hj, zero_add]
      have hstep := h.step s le_rfl hse
      have hle : p s i ≤ p (s + 1) i := by
        rw [hstep]; exact pos_step_ge hA hj (h.legal s le_rfl hse)
      have ht' : s + 1 ≤ t := by
        rcases Nat.lt_or_ge s t with h' | h'
        · omega
        · exact absurd (le_antisymm h1 h' ▸ ht) hj
      exact hle.trans (ih (s + 1) (s + (n + 1)) (by omega) (h.mono (Nat.le_succ s) le_rfl)
        ⟨t, ht', h2, ht⟩)

/-- After the last firing of `i`: `p e i ≥ -(value fired at i in [s, e))`. -/
lemma neg_Dn_le_pos {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {p : ℕ → ι → ℤ} {j : ℕ → ι} (i : ι) (s : ℕ) : ∀ e, s ≤ e → Play A p j s e →
    (∃ t, s ≤ t ∧ t < e ∧ j t = i) → -Dn p j i s e ≤ p e i := by
  intro e hse
  induction e, hse using Nat.le_induction with
  | base => rintro _ ⟨t, h1, h2, -⟩; omega
  | succ e hse ih =>
    rintro h ⟨t, h1, h2, ht⟩
    rw [Dn_succ p j i hse, h.step e hse (Nat.lt_succ_self e)]
    have hl := h.legal e hse (Nat.lt_succ_self e)
    have hD := Dn_nonneg (h.mono le_rfl (Nat.le_succ e)) i
    by_cases hj : j e = i
    · rw [if_pos hj]
      subst hj
      simp only [fire, hdiag]
      linarith
    · rw [if_neg hj, add_zero]
      have ht' : t < e := by
        rcases Nat.lt_or_ge t e with h' | h'
        · exact h'
        · exact absurd ((show t = e by omega) ▸ ht) hj
      exact (ih (h.mono le_rfl (Nat.le_succ e)) ⟨t, h1, ht', ht⟩).trans
        (pos_step_ge hA hj hl)

/-- **Two-sided estimate.** If every node of `K` fires during `[s, e)`, with `D = DK`:
`L (p s) ≤ M·D` and `-(M·D) ≤ L (p e)`. -/
lemma L_start_le {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) {K : Finset (ι)}
    {v : ι → ℤ} {M : ℤ} (hW : Witness A K v M) {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e : ℕ}
    (h : Play A p j s e) (hall : ∀ i ∈ K, ∃ t, s ≤ t ∧ t < e ∧ j t = i) :
    L K v (p s) ≤ M * DK p j K s e := by
  unfold L DK
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := pos_le_Dn hA i (e - s) s e (by obtain ⟨t, h1, h2, -⟩ := hall i hi; omega) h (hall i hi)
  have h2 := Dn_nonneg h i
  have h3 := hW.pos i hi
  have h4 := hW.le i hi
  nlinarith

lemma neg_le_L_end {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {K : Finset (ι)} {v : ι → ℤ} {M : ℤ} (hW : Witness A K v M) {p : ℕ → ι → ℤ}
    {j : ℕ → ι} {s e : ℕ} (h : Play A p j s e) (hse : s ≤ e)
    (hall : ∀ i ∈ K, ∃ t, s ≤ t ∧ t < e ∧ j t = i) :
    -(M * DK p j K s e) ≤ L K v (p e) := by
  unfold L DK
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := neg_Dn_le_pos hA hdiag i s e hse h (hall i hi)
  have h2 := Dn_nonneg h i
  have h3 := hW.pos i hi
  have h4 := hW.le i hi
  nlinarith

/-! ### Counting the charged intervals -/

lemma ratio_mono {M Bn : ℤ} (hM : 1 ≤ M) (m : ℕ) :
    ∀ d : ℕ, (M + 1) ^ (m + d) ≤ M ^ (m + d + 1) * Bn → (M + 1) ^ m ≤ M ^ (m + 1) * Bn := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro h
    apply ih
    have h1 : (M + 1) * (M + 1) ^ (m + d) ≤ M * (M ^ (m + d + 1) * Bn) := by
      have : (M + 1) ^ (m + (d + 1)) = (M + 1) * (M + 1) ^ (m + d) := by ring
      have h' : M ^ (m + (d + 1) + 1) * Bn = M * (M ^ (m + d + 1) * Bn) := by ring
      rw [this, h'] at h; exact h
    have h2 : M * (M + 1) ^ (m + d) ≤ (M + 1) * (M + 1) ^ (m + d) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    have h3 : M * (M + 1) ^ (m + d) ≤ M * (M ^ (m + d + 1) * Bn) := h2.trans h1
    exact le_of_mul_le_mul_left h3 (by linarith)

lemma not_le_of_ge {M Bn : ℤ} (hM : 1 ≤ M) {m t : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m)
    (ht : (M + 1) ^ t ≤ M ^ (t + 1) * Bn) : t < m := by
  by_contra h
  push Not at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact absurd (ratio_mono hM m d ht) (not_le.2 hm)

/-- **Counting lemma.** Intervals `k < N` with start scalars `a k`, end scalars `b k` and charges `d k`. -/
theorem count_bound {M Bn : ℤ} (hM : 1 ≤ M) {N : ℕ} {a b d : ℕ → ℤ}
    (hd1 : ∀ k < N, 1 ≤ d k) (hgain : ∀ k < N, a k + d k ≤ b k)
    (ha : ∀ k < N, a k ≤ M * d k) (hb : ∀ k < N, -(M * d k) ≤ b k)
    (hdB : ∀ k < N, d k ≤ Bn) (hchain : ∀ k, k + 1 < N → b k ≤ a (k + 1))
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) : N ≤ 2 * m + 2 := by
  -- growth of the start scalars: (M+1)^t a k ≤ M^t a (k+t)
  have stepA : ∀ k, k + 1 < N → (M + 1) * a k ≤ M * a (k + 1) := by
    intro k hk
    have h1 := hchain k hk; have h2 := hgain k (by omega); have h3 := ha k (by omega)
    nlinarith
  have growA : ∀ k t, k + t < N → (M + 1) ^ t * a k ≤ M ^ t * a (k + t) := by
    intro k t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro h
      have ih := ih (by omega)
      have hs := stepA (k + t) (by omega)
      have hM0 : (0 : ℤ) ≤ M := by linarith
      calc (M + 1) ^ (t + 1) * a k = (M + 1) * ((M + 1) ^ t * a k) := by ring
        _ ≤ (M + 1) * (M ^ t * a (k + t)) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = M ^ t * ((M + 1) * a (k + t)) := by ring
        _ ≤ M ^ t * (M * a (k + t + 1)) := mul_le_mul_of_nonneg_left hs (pow_nonneg hM0 _)
        _ = M ^ (t + 1) * a (k + (t + 1)) := by ring_nf
  -- growth of the end scalars backwards: (M+1)^t (-b (k+t)) ≤ M^t (-b k)
  have stepB : ∀ k, k + 1 < N → (M + 1) * -b (k + 1) ≤ M * -b k := by
    intro k hk
    have h1 := hchain k hk; have h2 := hgain (k + 1) hk; have h3 := hb (k + 1) hk
    nlinarith
  have growB : ∀ k t, k + t < N → (M + 1) ^ t * -b (k + t) ≤ M ^ t * -b k := by
    intro k t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro h
      have ih := ih (by omega)
      have hs := stepB (k + t) (by omega)
      have hM0 : (0 : ℤ) ≤ M := by linarith
      calc (M + 1) ^ (t + 1) * -b (k + (t + 1)) = (M + 1) ^ t * ((M + 1) * -b (k + t + 1)) := by
            ring_nf
        _ ≤ (M + 1) ^ t * (M * -b (k + t)) :=
            mul_le_mul_of_nonneg_left hs (pow_nonneg (by linarith) _)
        _ = M * ((M + 1) ^ t * -b (k + t)) := by ring
        _ ≤ M * (M ^ t * -b k) := mul_le_mul_of_nonneg_left ih hM0
        _ = M ^ (t + 1) * -b k := by ring
  have hM0 : (0 : ℤ) ≤ M := by linarith
  -- (A) a positive start scalar is followed by fewer than m intervals
  have claimA : ∀ k t, k + t < N → 0 < a k → t < m := by
    intro k t h hk
    refine not_le_of_ge hM hm ?_
    have g := growA k t h
    have h1 : (M + 1) ^ t ≤ (M + 1) ^ t * a k :=
      le_mul_of_one_le_right (pow_nonneg (by linarith) _) hk
    have h2 : M ^ t * a (k + t) ≤ M ^ t * (M * Bn) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 _)
      have := ha (k + t) h; have := hdB (k + t) h
      nlinarith
    calc (M + 1) ^ t ≤ M ^ t * (M * Bn) := h1.trans (g.trans h2)
      _ = M ^ (t + 1) * Bn := by ring
  -- (B) a negative end scalar occurs before index m
  have claimB : ∀ k, k < N → b k < 0 → k < m := by
    intro k h hk
    refine not_le_of_ge hM hm ?_
    have g := growB 0 k (by omega)
    simp only [zero_add] at g
    have h1 : (M + 1) ^ k ≤ (M + 1) ^ k * -b k :=
      le_mul_of_one_le_right (pow_nonneg (by linarith) _) (by linarith)
    have h2 : M ^ k * -b 0 ≤ M ^ k * (M * Bn) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 _)
      have := hb 0 (by omega); have := hdB 0 (by omega)
      nlinarith
    calc (M + 1) ^ k ≤ M ^ k * (M * Bn) := h1.trans (g.trans h2)
      _ = M ^ (k + 1) * Bn := by ring
  by_contra hN
  push Not at hN
  -- index m has b m ≥ 0, so a (m+2) > 0, and m+2 is followed by at least m intervals
  have hbm : 0 ≤ b m := by
    by_contra h; push Not at h; exact absurd (claimB m (by omega) h) (lt_irrefl m)
  have ha1 : 0 ≤ a (m + 1) := hbm.trans (hchain m (by omega))
  have hb1 : 1 ≤ b (m + 1) := by
    have := hgain (m + 1) (by omega); have := hd1 (m + 1) (by omega); linarith
  have ha2 : 0 < a (m + 2) := by
    have := hchain (m + 1) (by omega); linarith
  exact absurd (claimA (m + 2) m (by omega) ha2) (lt_irrefl m)

/-! ### The charging theorem for plays -/

lemma DK_nonneg {A : Matrix (ι) (ι) ℤ} {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e : ℕ}
    (h : Play A p j s e) (K : Finset (ι)) : 0 ≤ DK p j K s e :=
  Finset.sum_nonneg fun i _ => Dn_nonneg h i

lemma one_le_DK {A : Matrix (ι) (ι) ℤ} {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e : ℕ}
    (h : Play A p j s e) {K : Finset (ι)} {i : ι} (hi : i ∈ K)
    (hfire : ∃ t, s ≤ t ∧ t < e ∧ j t = i) : 1 ≤ DK p j K s e := by
  obtain ⟨t, h1, h2, ht⟩ := hfire
  have hterm : p t (j t) ≤ Dn p j i s e := by
    unfold Dn
    refine Finset.single_le_sum (f := fun t => p t (j t)) (fun t' ht' => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_Ico] at ht'
      exact (h.legal t' ht'.1.1 ht'.1.2).le
    · simp [Finset.mem_filter, Finset.mem_Ico, h1, h2, ht]
  have hDn : Dn p j i s e ≤ DK p j K s e :=
    Finset.single_le_sum (f := fun i => Dn p j i s e) (fun i' _ => Dn_nonneg h i') hi
  have := h.legal t h1 h2
  linarith

/-- **Charging theorem (round 9).** In a legal play on `[0, T)`, let `[s k, e k)`, `k < N`, be disjoint
intervals in increasing order in each of which every node of the witness `K` fires, and suppose each
carries at most `Bn` of fired value at nodes of `K`. If `M^(m+1)·Bn < (M+1)^m`, then `N ≤ 2m + 2`. -/
theorem charge_count {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {K : Finset (ι)} (hK : K.Nonempty) {v : ι → ℤ} {M : ℤ} (hM : 1 ≤ M)
    (hW : Witness A K v M) {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hplay : Play A p j 0 T)
    {N : ℕ} {s e : ℕ → ℕ} (hse : ∀ k < N, s k ≤ e k) (hT : ∀ k < N, e k ≤ T)
    (hord : ∀ k, k + 1 < N → e k ≤ s (k + 1))
    (hall : ∀ k < N, ∀ i ∈ K, ∃ t, s k ≤ t ∧ t < e k ∧ j t = i)
    {Bn : ℤ} (hB : ∀ k < N, DK p j K (s k) (e k) ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) : N ≤ 2 * m + 2 := by
  have pl : ∀ x y, x ≤ y → y ≤ T → Play A p j x y := fun x y _ hy => hplay.mono (Nat.zero_le x) hy
  obtain ⟨i0, hi0⟩ := hK
  refine count_bound (a := fun k => L K v (p (s k))) (b := fun k => L K v (p (e k)))
    (d := fun k => DK p j K (s k) (e k)) hM ?_ ?_ ?_ ?_ hB ?_ hm
  · intro k hk
    exact one_le_DK (pl _ _ (hse k hk) (hT k hk)) hi0 (hall k hk i0 hi0)
  · intro k hk
    exact L_gain hA hW (pl _ _ (hse k hk) (hT k hk)) (hse k hk)
  · intro k hk
    exact L_start_le hA hW (pl _ _ (hse k hk) (hT k hk)) (hall k hk)
  · intro k hk
    exact neg_le_L_end hA hdiag hW (pl _ _ (hse k hk) (hT k hk)) (hse k hk) (hall k hk)
  · intro k hk
    have hle := hord k hk
    have hT' : s (k + 1) ≤ T := (hse (k + 1) hk).trans (hT (k + 1) hk)
    have := L_gain hA hW (pl _ _ hle hT') hle
    have := DK_nonneg (pl _ _ hle hT') K
    simp only
    linarith

/-! ### Counting phases -/

/-- Phases charged to one witness: if the phases `k ∈ S` (with `k + 1 < R`) all fire every node of `K`,
there are at most `2m + 2` of them. -/
lemma card_charged {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {K : Finset (ι)} (hK : K.Nonempty) {v : ι → ℤ} {M : ℤ} (hM : 1 ≤ M)
    (hW : Witness A K v M) {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hplay : Play A p j 0 T)
    {R : ℕ} {q : ℕ → ℕ} (hq : Monotone q) (hqT : q R ≤ T) {S : Finset ℕ}
    (hS : ∀ k ∈ S, k + 1 < R)
    (hfire : ∀ k ∈ S, ∀ i ∈ K, ∃ t, q k ≤ t ∧ t < q (k + 1) ∧ j t = i)
    {Bn : ℤ} (hB : ∀ k ∈ S, DK p j K (q k) (q (k + 1)) ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) : S.card ≤ 2 * m + 2 := by
  set n := S.card
  let emb := S.orderEmbOfFin rfl
  let f : ℕ → ℕ := fun k => if h : k < n then emb ⟨k, h⟩ else 0
  have fmem : ∀ k (h : k < n), f k ∈ S := by
    intro k h; simp only [f, dif_pos h]; exact S.orderEmbOfFin_mem rfl _
  have fmono : ∀ k, k + 1 < n → f k + 1 ≤ f (k + 1) := by
    intro k h
    simp only [f, dif_pos h, dif_pos (show k < n by omega)]
    have : emb ⟨k, by omega⟩ < emb ⟨k + 1, h⟩ := emb.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
    omega
  refine charge_count hA hdiag hK hM hW hplay (N := n) (s := fun k => q (f k))
    (e := fun k => q (f k + 1)) (fun k _ => hq (Nat.le_succ _)) ?_ ?_ ?_ ?_ hm
  · intro k hk
    exact (hq (show f k + 1 ≤ R by have := hS _ (fmem k hk); omega)).trans hqT
  · intro k hk
    exact hq (fmono k hk)
  · intro k hk
    exact hfire _ (fmem k hk)
  · intro k hk
    exact hB _ (fmem k hk)

/-- **Phase count.** A legal play on `[0, T)` is cut into phases `[q k, q (k+1))`, `k < R`. Every phase
but the last is charged to a witness `w k ∈ W`, all of whose nodes fire in that phase. All witnesses
share the bound `M`, and each phase carries at most `Bn` of fired value at the nodes of any witness.
If `M^(m+1)·Bn < (M+1)^m`, then `R ≤ |W|·(2m + 2) + 1`. -/
theorem phase_count {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {M : ℤ} (hM : 1 ≤ M) {W : Finset (Finset (ι))} (vW : Finset (ι) → ι → ℤ)
    (hWit : ∀ K ∈ W, K.Nonempty ∧ Witness A K (vW K) M)
    {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hplay : Play A p j 0 T)
    {R : ℕ} {q : ℕ → ℕ} (hq : Monotone q) (hqT : q R ≤ T)
    (w : ℕ → Finset (ι)) (hw : ∀ k, k + 1 < R → w k ∈ W)
    (hfire : ∀ k, k + 1 < R → ∀ i ∈ w k, ∃ t, q k ≤ t ∧ t < q (k + 1) ∧ j t = i)
    {Bn : ℤ} (hB : ∀ k, k + 1 < R → ∀ K ∈ W, DK p j K (q k) (q (k + 1)) ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) :
    R ≤ W.card * (2 * m + 2) + 1 := by
  have hcard : (Finset.range (R - 1)).card =
      ∑ K ∈ W, ((Finset.range (R - 1)).filter (fun k => w k = K)).card :=
    Finset.card_eq_sum_card_fiberwise fun k hk => hw k (by simp at hk; omega)
  have hle : ∀ K ∈ W, ((Finset.range (R - 1)).filter (fun k => w k = K)).card ≤ 2 * m + 2 := by
    intro K hK
    obtain ⟨hne, hWK⟩ := hWit K hK
    refine card_charged hA hdiag hne hM hWK hplay hq hqT ?_ ?_ ?_ hm
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact hk.2 ▸ hfire k (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact hB k (by omega) K hK
  have hsum := Finset.sum_le_sum hle
  rw [← hcard, Finset.card_range, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- **Step count.** If moreover every phase has at most `P` steps (`q (k+1) ≤ q k + P`), `q 0 = 0` and
`q R = T`, then the play has at most `(|W|·(2m + 2) + 1)·P` steps. -/
theorem step_count {A : Matrix (ι) (ι) ℤ} (hA : OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {M : ℤ} (hM : 1 ≤ M) {W : Finset (Finset (ι))} (vW : Finset (ι) → ι → ℤ)
    (hWit : ∀ K ∈ W, K.Nonempty ∧ Witness A K (vW K) M)
    {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hplay : Play A p j 0 T)
    {R : ℕ} {q : ℕ → ℕ} (hq : Monotone q) (hq0 : q 0 = 0) (hqT : q R = T)
    {P : ℕ} (hP : ∀ k < R, q (k + 1) ≤ q k + P)
    (w : ℕ → Finset (ι)) (hw : ∀ k, k + 1 < R → w k ∈ W)
    (hfire : ∀ k, k + 1 < R → ∀ i ∈ w k, ∃ t, q k ≤ t ∧ t < q (k + 1) ∧ j t = i)
    {Bn : ℤ} (hB : ∀ k, k + 1 < R → ∀ K ∈ W, DK p j K (q k) (q (k + 1)) ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) :
    T ≤ (W.card * (2 * m + 2) + 1) * P := by
  have hR := phase_count hA hdiag hM vW hWit hplay hq hqT.le w hw hfire hB hm
  have hqk : ∀ k ≤ R, q k ≤ k * P := by
    intro k hk
    induction k with
    | zero => simp [hq0]
    | succ k ih =>
      have := hP k (by omega); have := ih (by omega)
      nlinarith
  calc T = q R := hqT.symm
    _ ≤ R * P := hqk R le_rfl
    _ ≤ (W.card * (2 * m + 2) + 1) * P := Nat.mul_le_mul_right P hR

/-- The value fired at `K` during `[s, e)` is at most the total value fired during `[s, e)`. -/
lemma DK_le_sum {A : Matrix ι ι ℤ} {p : ℕ → ι → ℤ} {j : ℕ → ι} {s e : ℕ} (h : Play A p j s e)
    (K : Finset ι) : DK p j K s e ≤ ∑ t ∈ Finset.Ico s e, p t (j t) := by
  classical
  unfold DK Dn
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_Ico] at ht
  have := (h.legal t ht.1 ht.2).le
  split_ifs <;> linarith

end UGCharge

end QuiverMutation
