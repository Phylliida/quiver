import QuiverMutation.LinN.RootBasic

/-!
# Theorem N, Lemma 2.1 (part 2): forbidden configurations in a positive definite GCM

`docs/lean-ug/LINN-BLUEPRINT.md` §1, step 4. Each lemma exhibits a nonzero integer vector with `Q ≤ 0` on a
configuration of distinct vertices with prescribed adjacencies (`A = −1`); extra edges only lower `Q`.

* `off_ge`: off-diagonal entries are `≥ −1`.
* Paths `p k`, `i ≤ k ≤ j` (`PathOn`): `path_Q_le` (`Q(1_P) ≤ 2`), `chord_false` (a chord closes a cycle),
  `cycle_u_false` (an outside vertex adjacent to two path vertices), `dtilde_false` (two leaves at each end of
  a path, D̃_m; `i = j` is D̃₄).
* `config_false`: a fixed configuration given by an edge list and a weight vector with `Q ≤ 0` (used for
  Ẽ₆, Ẽ₇, Ẽ₈, whose null vectors are checked by `decide`).
-/

namespace QuiverMutation.LinN

open UGFinite Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

lemma Q_e_e' (a b : ι) : Q A (e a) (e b) = A a b := by
  rw [Q_e_left]; simp [e, Pi.single_apply]

lemma Q_sum_left {κ : Type*} (s : Finset κ) (f : κ → ι → ℤ) (y : ι → ℤ) :
    Q A (∑ k ∈ s, f k) y = ∑ k ∈ s, Q A (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Q_add_left, ih]

lemma Q_sum_right {κ : Type*} (s : Finset κ) (f : κ → ι → ℤ) (x : ι → ℤ) :
    Q A x (∑ k ∈ s, f k) = ∑ k ∈ s, Q A x (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Q_add_right, ih]

lemma e_nonneg (a i : ι) : 0 ≤ e a i := by simp only [e, Pi.single_apply]; split_ifs <;> norm_num

lemma e_self (a : ι) : e a a = 1 := by simp [e]

/-- **Off-diagonal entries are `≥ −1`** (`Q(e_i + e_j) = 4 + 2A_ij > 0`). -/
lemma off_ge (hA : GCM A) (hpd : PosDefZ A) {i j : ι} (hij : i ≠ j) : -1 ≤ A i j := by
  have hne : e i + e j ≠ (0 : ι → ℤ) := by
    intro h; have := congr_fun h i; simp [e, hij] at this
  have := hpd _ hne
  rw [Q_add_self hA, Q_e_e', Q_e_e', Q_e_e', hA.diag, hA.diag] at this
  omega

/-- A nonzero vector with `Q ≤ 0` contradicts positive definiteness. -/
lemma false_of_Q (hpd : PosDefZ A) {x : ι → ℤ} {i : ι} (hx : 0 < x i) (hQ : Q A x x ≤ 0) : False := by
  have hne : x ≠ 0 := by rintro rfl; simp at hx
  have := hpd x hne; omega

/-! ### Paths -/

/-- `p i, …, p j` is a path: injective, with consecutive vertices adjacent. -/
structure PathOn (A : Matrix ι ι ℤ) (p : ℕ → ι) (i j : ℕ) : Prop where
  inj : ∀ a b, i ≤ a → a ≤ j → i ≤ b → b ≤ j → p a = p b → a = b
  adj : ∀ k, i ≤ k → k < j → A (p k) (p (k + 1)) = -1

lemma PathOn.mono_right {p : ℕ → ι} {i j j' : ℕ} (h : PathOn A p i j) (hj : j' ≤ j) : PathOn A p i j' :=
  ⟨fun a b h1 h2 h3 h4 => h.inj a b h1 (h2.trans hj) h3 (h4.trans hj), fun k h1 h2 => h.adj k h1 (by omega)⟩

/-- The indicator `Σ_{i ≤ k ≤ j} e_{p k}` of a path segment. -/
def seg (p : ℕ → ι) (i j : ℕ) : ι → ℤ := ∑ k ∈ Icc i j, e (p k)

lemma seg_succ (p : ℕ → ι) {i j : ℕ} (h : i ≤ j + 1) : seg p i (j + 1) = seg p i j + e (p (j + 1)) := by
  unfold seg
  rw [← Finset.insert_Icc_right_eq_Icc_add_one h, sum_insert (by simp), add_comm]

lemma seg_nonneg (p : ℕ → ι) (i j : ℕ) (x : ι) : 0 ≤ seg p i j x := by
  unfold seg; rw [Finset.sum_apply]; exact sum_nonneg fun k _ => e_nonneg _ _

lemma seg_ge (p : ℕ → ι) {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) : 1 ≤ seg p i j (p k) := by
  unfold seg; rw [Finset.sum_apply]
  have := single_le_sum (f := fun k' => e (p k') (p k)) (fun k' _ => e_nonneg _ _)
    (mem_Icc.2 ⟨h1, h2⟩)
  simpa [e_self] using this

lemma Q_seg_e (p : ℕ → ι) (i j : ℕ) (v : ι) : Q A (seg p i j) (e v) = ∑ k ∈ Icc i j, A (p k) v := by
  unfold seg; rw [Q_sum_left]; simp only [Q_e_e']

/-- The pairing of a segment with an outside vertex is at most the sum over chosen adjacencies. -/
lemma Q_seg_e_le (hA : GCM A) (p : ℕ → ι) {i j : ℕ} {v : ι} (hv : ∀ k, i ≤ k → k ≤ j → p k ≠ v)
    (D : Finset ℕ) (hD : D ⊆ Icc i j) : Q A (seg p i j) (e v) ≤ ∑ k ∈ D, A (p k) v := by
  rw [Q_seg_e, ← sum_sdiff hD]
  have : ∑ k ∈ Icc i j \ D, A (p k) v ≤ 0 := sum_nonpos fun k hk => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_sdiff.1 hk).1
    exact hA.off _ _ (hv k h1 h2)
  linarith

/-- **A path segment has `Q ≤ 2`.** -/
theorem path_Q_le (hA : GCM A) {p : ℕ → ι} {i j : ℕ} (hij : i ≤ j) (hP : PathOn A p i j) :
    Q A (seg p i j) (seg p i j) ≤ 2 := by
  induction j, hij using Nat.le_induction with
  | base =>
    unfold seg; rw [Icc_self, sum_singleton, Q_e_e', hA.diag]
  | succ j hj ih =>
    have ih := ih (hP.mono_right (by omega))
    have hc : Q A (seg p i j) (e (p (j + 1))) ≤ A (p j) (p (j + 1)) := by
      have := Q_seg_e_le hA p (v := p (j + 1)) (j := j)
        (fun k h1 h2 h => by have := hP.inj k (j + 1) h1 (by omega) (by omega) le_rfl h; omega)
        {j} (by simp [hj])
      simpa using this
    rw [seg_succ p (by omega), Q_add_self hA, Q_e_e', hA.diag]
    rw [hP.adj j hj (by omega)] at hc
    linarith

/-- **A chord closes a cycle.** -/
theorem chord_false (hA : GCM A) (hpd : PosDefZ A) {p : ℕ → ι} {i j : ℕ} (hij : i + 2 ≤ j)
    (hP : PathOn A p i j) (hc : A (p i) (p j) = -1) : False := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 := path_Q_le hA (by omega : i ≤ j') (hP.mono_right (by omega))
  have h2 : Q A (seg p i j') (e (p (j' + 1))) ≤ A (p i) (p (j' + 1)) + A (p j') (p (j' + 1)) := by
    have := Q_seg_e_le hA p (v := p (j' + 1)) (j := j')
      (fun k h1 h2 h => by have := hP.inj k (j' + 1) h1 (by omega) (by omega) le_rfl h; omega)
      {i, j'} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp <;> omega)
    rwa [sum_pair (by omega)] at this
  rw [hc, hP.adj j' (by omega) (by omega)] at h2
  have hQ : Q A (seg p i (j' + 1)) (seg p i (j' + 1)) ≤ 0 := by
    rw [seg_succ p (by omega), Q_add_self hA, Q_e_e', hA.diag]; linarith
  exact false_of_Q hpd (lt_of_lt_of_le one_pos (seg_ge p (k := i) le_rfl (by omega))) hQ

/-- **An outside vertex adjacent to two vertices of a path closes a cycle.** -/
theorem cycle_u_false (hA : GCM A) (hpd : PosDefZ A) {p : ℕ → ι} {i j : ℕ} (hij : i < j)
    (hP : PathOn A p i j) {v : ι} (hv : ∀ k, i ≤ k → k ≤ j → p k ≠ v) (h1 : A (p i) v = -1)
    (h2 : A (p j) v = -1) : False := by
  have hs := path_Q_le hA hij.le hP
  have hc : Q A (seg p i j) (e v) ≤ A (p i) v + A (p j) v := by
    have := Q_seg_e_le hA p hv {i, j} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp <;> omega)
    rwa [sum_pair hij.ne] at this
  have hQ : Q A (seg p i j + e v) (seg p i j + e v) ≤ 0 := by
    rw [Q_add_self hA, Q_e_e', hA.diag]; rw [h1, h2] at hc; linarith
  have hx : 0 < (seg p i j + e v) (p i) := by
    simp only [Pi.add_apply]; have := seg_ge p (k := i) le_rfl hij.le; have := e_nonneg v (p i); omega
  exact false_of_Q hpd hx hQ

/-- **D̃: two leaves at each end of a path** (`i = j`: a vertex of degree 4). -/
theorem dtilde_false (hA : GCM A) (hpd : PosDefZ A) {p : ℕ → ι} {i j : ℕ} (hij : i ≤ j)
    (hP : PathOn A p i j) {a b c d : ι}
    (hout : ∀ k, i ≤ k → k ≤ j → p k ≠ a ∧ p k ≠ b ∧ p k ≠ c ∧ p k ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : A (p i) a = -1) (hb : A (p i) b = -1) (hc : A (p j) c = -1) (hd : A (p j) d = -1) : False := by
  have hs := path_Q_le hA hij hP
  have hcr : ∀ v, (∀ k, i ≤ k → k ≤ j → p k ≠ v) → ∀ k0, i ≤ k0 → k0 ≤ j → A (p k0) v = -1 →
      Q A (seg p i j) (e v) ≤ -1 := by
    intro v hv k0 h1 h2 hk
    have := Q_seg_e_le hA p hv {k0} (by simp [h1, h2])
    simpa [hk] using this
  have ca := hcr a (fun k h1 h2 => (hout k h1 h2).1) i le_rfl hij ha
  have cb := hcr b (fun k h1 h2 => (hout k h1 h2).2.1) i le_rfl hij hb
  have cc := hcr c (fun k h1 h2 => (hout k h1 h2).2.2.1) j hij le_rfl hc
  have cd := hcr d (fun k h1 h2 => (hout k h1 h2).2.2.2) j hij le_rfl hd
  set w : ι → ℤ := e a + e b + e c + e d
  have hw : Q A w w ≤ 8 := by
    simp only [w, Q_add_left, Q_add_right, Q_e_e', hA.diag]
    have := hA.off a b hab; have := hA.off a c hac; have := hA.off a d had
    have := hA.off b c hbc; have := hA.off b d hbd; have := hA.off c d hcd
    rw [hA.symm b a, hA.symm c a, hA.symm d a, hA.symm c b, hA.symm d b, hA.symm d c]
    linarith
  have hsw : Q A (seg p i j) w ≤ -4 := by
    simp only [w, Q_add_right]; linarith
  have hQ : Q A ((2 : ℤ) • seg p i j + w) ((2 : ℤ) • seg p i j + w) ≤ 0 := by
    rw [Q_add_self hA, Q_smul_left, Q_smul_left, Q_smul_right]; nlinarith
  have hx : 0 < ((2 : ℤ) • seg p i j + w) (p i) := by
    have h1 := seg_ge p (k := i) le_rfl hij
    have : 0 ≤ w (p i) := by
      simp only [w, Pi.add_apply]
      have := e_nonneg a (p i); have := e_nonneg b (p i); have := e_nonneg c (p i)
      have := e_nonneg d (p i); omega
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
  exact false_of_Q hpd hx hQ

/-! ### Fixed configurations -/

/-- The GCM of a simple graph on `Fin m` given by an edge list. -/
def edgeM {m : ℕ} (E : List (Fin m × Fin m)) : Matrix (Fin m) (Fin m) ℤ :=
  fun a b => if a = b then 2 else if (a, b) ∈ E ∨ (b, a) ∈ E then -1 else 0

/-- `Σ_a δ_a e_{f a}`. -/
def pushV {m : ℕ} (f : Fin m → ι) (δ : Fin m → ℤ) : ι → ℤ := ∑ a, δ a • e (f a)

lemma Q_pushV {m : ℕ} (f : Fin m → ι) (δ : Fin m → ℤ) :
    Q A (pushV f δ) (pushV f δ) = ∑ a, ∑ b, δ a * A (f a) (f b) * δ b := by
  unfold pushV
  rw [Q_sum_left]
  refine sum_congr rfl fun a _ => ?_
  rw [Q_sum_right]
  refine sum_congr rfl fun b _ => ?_
  rw [Q_smul_left, Q_smul_right, Q_e_e']; ring

/-- **A fixed forbidden configuration**: distinct vertices `f a` with the edges of `E` present and weights
`δ ≥ 0` (not all zero) with `Σ δ_a δ_b (edgeM E)_{ab} ≤ 0`. -/
theorem config_false (hA : GCM A) (hpd : PosDefZ A) {m : ℕ} (f : Fin m → ι) (hf : Function.Injective f)
    (E : List (Fin m × Fin m)) (hE : ∀ x ∈ E, A (f x.1) (f x.2) = -1) (δ : Fin m → ℤ)
    (hδ : ∀ a, 0 ≤ δ a) (a0 : Fin m) (ha0 : 0 < δ a0)
    (hQ : ∑ a, ∑ b, δ a * edgeM E a b * δ b ≤ 0) : False := by
  have hle : Q A (pushV f δ) (pushV f δ) ≤ 0 := by
    rw [Q_pushV]
    refine le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) hQ
    have hab : 0 ≤ δ a * δ b := mul_nonneg (hδ a) (hδ b)
    have : A (f a) (f b) ≤ edgeM E a b := by
      unfold edgeM
      split_ifs with h1 h2
      · rw [h1, hA.diag]
      · rcases h2 with h2 | h2
        · exact (hE _ h2).le
        · rw [hA.symm]; exact (hE _ h2).le
      · exact hA.off _ _ (hf.ne h1)
    nlinarith
  have hx : 0 < pushV f δ (f a0) := by
    have h1 : pushV f δ (f a0) = ∑ a, δ a * e (f a) (f a0) := by
      unfold pushV; rw [Finset.sum_apply]; rfl
    have := single_le_sum (f := fun a => δ a * e (f a) (f a0))
      (fun a _ => mul_nonneg (hδ a) (e_nonneg _ _)) (mem_univ a0)
    simp only [e_self, mul_one] at this
    omega
  exact false_of_Q hpd hx hle

end QuiverMutation.LinN
