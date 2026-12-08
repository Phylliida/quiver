import QuiverMutation.TangNP.Instance

/-!
# Tang's reduction on `Fin N` and its correctness (Tang, Theorem `thm:strong-np`)

Tang (hexagon:2611.00163), Theorem `thm:strong-np`: "Mutation equivalence up to simultaneous
permutation is NP-hard on pairs of even skew-symmetric integer matrices of order `N` whose entries have
magnitude `O(N³)`. The reduction is polynomial also when the matrix entries are given in unary."

* `X3C.eqv`: an explicit (computable) bijection of Tang's vertex set with `Fin N`, `N = m + 21K + 12`.
* `tangReduce`: Tang's reduction — "Send the empty universe to two zero matrices of order two. If some
  element appears in no triple, use the zero matrix and the matrix for a single edge of weight two on
  two vertices." Otherwise the pair `(X, Y)`.
* **`tangReduce_correct`**: `I.HasExactCover ↔ MutEquiv (tangReduce I).2.1 (tangReduce I).2.2`.
* `tangReduce_skew`, `tangReduce_even`: both outputs are even skew-symmetric integer matrices.
* `tangReduce_order_main`: `N = m + 21K + 12` (Tang's order); `tangReduce_order`: `N ≤ m₀ + 23K + 20`.
* `X_entry_le`, `Y_entry_le`: Tang's bound `max{a²K/2, 2aKM, G}` on the entries;
  `tangReduce_entry_le`: all entries are at most `400 (K+1)³`, and `tangReduce_entry_le_N`: at most
  `400 N³` (Tang's `O(N³)`).
-/

namespace TangNP

open QuiverMutation Matrix Tang

/-! ### Indexing by `Fin N` -/

/-- Principal vertices `Fin m ⊕ Option (Fin 4)` as `Fin (m + 5)`. -/
def vEquiv (m : ℕ) : V m ≃ Fin (m + 5) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) (finSuccEquiv 4).symm).trans finSumFinEquiv

/-- `Option (Fin n)` as `Fin (n + 1)`. -/
def dEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm

namespace X3C

variable (I : X3C)

/-- Tang's order `N = m + 21K + 12`. -/
def N : ℕ := I.m + 21 * I.q + 12

/-- An explicit bijection of Tang's vertex set with `Fin N`. -/
def eqv : Old I.m I.Data ⊕ Tri I.Data ≃ Fin I.N :=
  ((Equiv.sumCongr ((Equiv.sumCongr (vEquiv I.m) (dEquiv (3 * I.q))).trans finSumFinEquiv)
    ((Equiv.prodCongr (dEquiv (3 * I.q))
      ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 3))).trans finProdFinEquiv)).trans
        finProdFinEquiv)).trans finSumFinEquiv).trans (finCongr (by unfold N; ring))

/-- The source on `Fin N`. -/
def src : Mat I.N := Matrix.reindex I.eqv I.eqv I.X

/-- The target on `Fin N`. -/
def tgt : Mat I.N := Matrix.reindex I.eqv I.eqv I.Y

end X3C

/-- A single edge of weight two on two vertices. -/
def edge2 : Mat 2 := !![0, 2; -2, 0]

/-- **Tang's reduction** from X3C to pairs of skew-symmetric integer matrices. -/
def tangReduce (I : X3C) : Σ N : ℕ, Mat N × Mat N :=
  if I.q = 0 then ⟨2, 0, 0⟩
  else if I.Covered then ⟨I.N, I.src, I.tgt⟩ else ⟨2, 0, edge2⟩

lemma tangReduce_q0 (I : X3C) (hq : I.q = 0) : tangReduce I = ⟨2, 0, 0⟩ := by
  unfold tangReduce; rw [if_pos hq]

lemma tangReduce_main (I : X3C) (hq : I.q ≠ 0) (hc : I.Covered) :
    tangReduce I = ⟨I.N, I.src, I.tgt⟩ := by
  unfold tangReduce; rw [if_neg hq, if_pos hc]

lemma tangReduce_unc (I : X3C) (hq : I.q ≠ 0) (hc : ¬ I.Covered) :
    tangReduce I = ⟨2, 0, edge2⟩ := by
  unfold tangReduce; rw [if_neg hq, if_neg hc]

/-! ### Correctness -/

lemma mutateSeq_zero {n : ℕ} (ks : List (Fin n)) : mutateSeq ks (0 : Mat n) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h0 : mutate k (0 : Mat n) = 0 := by
      ext i j; simp [mutate, pos]
    simp only [mutateSeq] at ih ⊢
    rw [List.foldl_cons, h0]; exact ih

lemma not_mutEquiv_zero_edge2 : ¬ MutEquiv (0 : Mat 2) edge2 := by
  rintro ⟨ks, π, h⟩
  rw [mutateSeq_zero] at h
  have := congrFun (congrFun h (π.symm 0)) (π.symm 1)
  simp [relabel, edge2] at this

lemma mutEquiv_self {n : ℕ} (B : Mat n) : MutEquiv B B := ⟨[], 1, by ext i j; rfl⟩

/-- **Correctness of Tang's reduction** (Tang, Theorem `thm:strong-np`, §9): an X3C instance has an
exact cover iff the two output matrices are mutation equivalent up to simultaneous relabelling. -/
theorem tangReduce_correct (I : X3C) :
    I.HasExactCover ↔ MutEquiv (tangReduce I).2.1 (tangReduce I).2.2 := by
  by_cases hq : I.q = 0
  · rw [tangReduce_q0 I hq]
    refine ⟨fun _ => mutEquiv_self _, fun _ => ⟨∅, fun e => ?_⟩⟩
    exact absurd e.2 (by omega)
  by_cases hc : I.Covered
  · rw [tangReduce_main I hq hc]
    show I.HasExactCover ↔ MutEquiv (Matrix.reindex I.eqv I.eqv I.X) (Matrix.reindex I.eqv I.eqv I.Y)
    rw [mutEquiv_reindex_iff]
    exact ⟨I.main_yes, I.main_no (by omega)⟩
  · rw [tangReduce_unc I hq hc]
    refine ⟨fun ⟨C, hC⟩ => ?_, fun h => absurd h not_mutEquiv_zero_edge2⟩
    exfalso
    unfold X3C.Covered at hc
    push Not at hc
    obtain ⟨e, he⟩ := hc
    have := hC e
    rw [Finset.card_eq_one] at this
    obtain ⟨j, hj⟩ := this
    have hjm : j ∈ C.filter fun i => e ∈ I.sets.get i := by rw [hj]; simp
    exact he _ (List.get_mem _ _) (Finset.mem_filter.1 hjm).2

/-! ### Even skew-symmetric outputs -/

namespace X3C

variable (I : X3C)

lemma X0_skew : GIsSkew I.X0 := by rw [X0_eq]; exact MA_skew _ _ _ _ (fun _ _ => by simp)

lemma Y0_skew : GIsSkew I.Y0 := by
  rw [Y0_eq]
  intro x y
  have := MA_skew I.h I.q ∅ I.ρY (δ := 0) (fun _ _ => by simp) x y
  simp [this]

lemma Y0_even (x y : Old I.m I.Data) : Even (I.Y0 x y) := by
  rw [Y0_eq]
  have he : Even I.h := even_iff_two_dvd.2 I.h_even
  have ha := I.a_eq
  rcases x with ((i | _ | j) | (_ | e)) <;> rcases y with ((k | _ | l) | (_ | f)) <;>
    simp [ρY, he, ha, Int.even_mul, Int.even_pow, parity_simps] <;> split_ifs <;> simp

lemma G_even : Even I.G := ⟨I.M ^ 2, by simp only [G]; ring⟩

lemma X_skew : GIsSkew I.X := attach_skew I.X0_skew _
lemma Y_skew : GIsSkew I.Y := attach_skew I.Y0_skew _
lemma X_even (x y) : Even (I.X x y) := attach_even I.X0_even (fun _ => I.G_even) x y
lemma Y_even (x y) : Even (I.Y x y) := attach_even I.Y0_even (fun _ => I.G_even) x y

end X3C

lemma isSkew_reindex {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {B : Matrix ι ι ℤ} (hB : GIsSkew B) :
    IsSkew (Matrix.reindex e e B) := fun i j => hB _ _

lemma edge2_skew : IsSkew edge2 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge2]

/-- Both outputs are skew-symmetric. -/
theorem tangReduce_skew (I : X3C) : IsSkew (tangReduce I).2.1 ∧ IsSkew (tangReduce I).2.2 := by
  by_cases hq : I.q = 0
  · rw [tangReduce_q0 I hq]; exact ⟨fun i j => by simp, fun i j => by simp⟩
  by_cases hc : I.Covered
  · rw [tangReduce_main I hq hc]; exact ⟨isSkew_reindex _ I.X_skew, isSkew_reindex _ I.Y_skew⟩
  · rw [tangReduce_unc I hq hc]; exact ⟨fun i j => by simp, edge2_skew⟩

/-- All output entries are even (Tang: "All entries are even"). -/
theorem tangReduce_even (I : X3C) :
    (∀ i j, Even ((tangReduce I).2.1 i j)) ∧ ∀ i j, Even ((tangReduce I).2.2 i j) := by
  by_cases hq : I.q = 0
  · rw [tangReduce_q0 I hq]; exact ⟨fun i j => by simp, fun i j => by simp⟩
  by_cases hc : I.Covered
  · rw [tangReduce_main I hq hc]; exact ⟨fun i j => I.X_even _ _, fun i j => I.Y_even _ _⟩
  · rw [tangReduce_unc I hq hc]
    refine ⟨fun i j => by simp, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [edge2]

/-! ### Order and entry bounds -/

/-- Tang's order in the main case: `N = m + 21K + 12`. -/
theorem tangReduce_order_main (I : X3C) (hq : I.q ≠ 0) (hc : I.Covered) :
    (tangReduce I).1 = I.m + 21 * I.q + 12 := by
  rw [tangReduce_main I hq hc]; rfl

/-- The order is linear in the instance size: `N ≤ m₀ + 23K + 20`. -/
theorem tangReduce_order (I : X3C) : (tangReduce I).1 ≤ I.sets.length + 23 * I.q + 20 := by
  by_cases hq : I.q = 0
  · rw [tangReduce_q0 I hq]; show 2 ≤ _; omega
  by_cases hc : I.Covered
  · rw [tangReduce_main I hq hc]
    show I.m + 21 * I.q + 12 ≤ _
    have : I.m ≤ I.sets.length + 2 * I.q + 7 := by unfold X3C.m; omega
    omega
  · rw [tangReduce_unc I hq hc]; show 2 ≤ _; omega

/-- Entries of a matrix with attached triangles. -/
lemma attach_abs_le {α β : Type*} [DecidableEq β] {M0 : Matrix (α ⊕ β) (α ⊕ β) ℤ} {G T : ℤ}
    (hM : ∀ x y, |M0 x y| ≤ T) (hG0 : 0 ≤ G) (hGT : G ≤ T) (x y : (α ⊕ β) ⊕ Tri β) :
    |attach M0 (fun _ => G) x y| ≤ T := by
  have hT : 0 ≤ T := le_trans hG0 hGT
  rcases x with x | t <;> rcases y with y | t'
  · exact hM x y
  · rcases x with a | f
    · simp [hT]
    · simp only [attach_of_tr, att]; split_ifs <;> simp [abs_of_nonneg hG0, hGT, hT]
  · rcases y with a | f
    · simp [hT]
    · simp only [attach_tr_of, att]; split_ifs <;> simp [abs_of_nonneg hG0, hGT, hT]
  · simp only [attach_tr_tr, triBlock]
    split_ifs
    · simp only [cyc3]; split_ifs <;> simp [abs_of_nonneg hG0, hGT, hT]
    · simp [hT]

/-- Entries of a first-cube base. -/
lemma base_abs_le {m : ℕ} {D : Type*} [DecidableEq D] {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h T : ℤ}
    {K : ℕ} (ρ : D → RD m) (hh : 0 ≤ h) (h1 : 2 * h ≤ T) (h2 : 2 * h ^ 2 * K ≤ T)
    (hU : ∀ r i, |(ρ r).U i| ≤ T) (hc : ∀ r, |(ρ r).c| ≤ T) (hd : ∀ r, |(ρ r).d| ≤ T)
    (x y : Old m D) : |(ε • MA h K ∅ ρ 0) x y| ≤ T := by
  have hab : ∀ z : ℤ, |ε * z| = |z| := by intro z; rcases hε with rfl | rfl <;> simp
  have hT : 0 ≤ T := le_trans (by linarith) h1
  have hK : (0 : ℤ) ≤ 2 * h ^ 2 * K := by positivity
  simp only [Matrix.smul_apply, smul_eq_mul, hab]
  rcases x with (i | _ | j) | r <;> rcases y with (k | _ | l) | r' <;>
    simp only [b_cc, b_cp, b_cq, b_pc, b_qc, b_pp, b_qq, b_pq, b_qp, b_rc, b_rp, b_rq, b_cr, b_pr,
      b_qr, b_rr, Matrix.zero_apply, abs_zero, abs_neg, hT, hU, hc, hd]
  all_goals first
    | (rw [abs_of_nonneg hh]; linarith)
    | (rw [abs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * h)]; linarith)
    | (rw [abs_of_nonneg hK]; linarith)

namespace X3C

variable (I : X3C)

/-- Tang's entry bound `max{a²K/2, 2aKM, G}` (with `a²K/2 = 2h²K`). -/
def Tmax : ℤ := max (2 * I.h ^ 2 * I.q) (max (2 * I.a * I.q * I.M) I.G)

lemma Tmax_facts : 2 * I.h ≤ I.G ∧ 2 * I.M ≤ I.G ∧ 2 * I.a * I.M ≤ I.G ∧ 0 ≤ I.G := by
  have hh := I.h_ge
  have hM := I.M_eq
  have ha := I.a_eq
  simp only [G]
  refine ⟨by nlinarith, by nlinarith, ?_, by positivity⟩
  rw [ha]; nlinarith

lemma row_facts : 0 ≤ I.h ∧ 0 ≤ I.M ∧ 0 ≤ I.a ∧ (0 : ℤ) ≤ I.q ∧ 0 ≤ I.a * I.M ∧
    0 ≤ I.a * I.q * I.M := by
  have hh := I.h_ge
  have hM := I.M_eq
  have ha := I.a_eq
  have hq0 : (0 : ℤ) ≤ I.q := by positivity
  have h1 : 0 ≤ I.M := by linarith
  have h2 : 0 ≤ I.a := by linarith
  exact ⟨by linarith, h1, h2, hq0, mul_nonneg h2 h1, mul_nonneg (mul_nonneg h2 hq0) h1⟩

/-- **Tang's entry bound** for the source: `|x_ij| ≤ max{a²K/2, 2aKM, G}`. -/
theorem X_entry_le (x y : Old I.m I.Data ⊕ Tri I.Data) : |I.X x y| ≤ I.Tmax := by
  obtain ⟨f1, f2, f3, f4⟩ := I.Tmax_facts
  obtain ⟨hh0, hM0, ha0, hq0, haM, haqM⟩ := I.row_facts
  have hG : I.G ≤ I.Tmax := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA : 2 * I.a * I.q * I.M ≤ I.Tmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX : I.X = attach ((1 : ℤ) • MA I.h I.q ∅ I.ρB 0) (fun _ => I.G) := by
    rw [one_smul, ← X0_eq]; rfl
  rw [hX]
  refine attach_abs_le (T := I.Tmax) (fun x y => base_abs_le (T := I.Tmax) (Or.inl rfl) I.ρB hh0
    (by linarith) (le_max_left _ _) ?_ ?_ ?_ x y) f4 hG x y
  · rintro (_ | e) i <;> simp only [ρB]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · split_ifs
      · rw [mul_one, abs_of_nonneg (by linarith)]; linarith
      · simp only [mul_zero, abs_zero]; linarith
  · rintro (_ | e) <;> simp only [ρB, abs_zero] <;> linarith
  · rintro (_ | e) <;> simp only [ρB]
    · rw [abs_of_nonneg (by linarith)]; exact hA
    · rw [abs_of_nonneg (by linarith)]; linarith

/-- **Tang's entry bound** for the target. -/
theorem Y_entry_le (x y : Old I.m I.Data ⊕ Tri I.Data) : |I.Y x y| ≤ I.Tmax := by
  obtain ⟨f1, f2, f3, f4⟩ := I.Tmax_facts
  obtain ⟨hh0, hM0, ha0, hq0, haM, haqM⟩ := I.row_facts
  have hG : I.G ≤ I.Tmax := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA : 2 * I.a * I.q * I.M ≤ I.Tmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hY : I.Y = attach ((-1 : ℤ) • MA I.h I.q ∅ I.ρY 0) (fun _ => I.G) := by
    rw [neg_one_smul, ← Y0_eq]; rfl
  rw [hY]
  refine attach_abs_le (T := I.Tmax) (fun x y => base_abs_le (T := I.Tmax) (Or.inr rfl) I.ρY hh0
    (by linarith) (le_max_left _ _) ?_ ?_ ?_ x y) f4 hG x y
  · rintro (_ | e) i <;> simp only [ρY, abs_neg]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · split_ifs
      · rw [mul_one, abs_of_nonneg (by linarith)]; linarith
      · simp only [mul_zero, abs_zero]; linarith
  · rintro (_ | e) <;> simp only [ρY, abs_neg]
    · rw [abs_of_nonneg haqM]; linarith
    · rw [abs_of_nonneg haM]; linarith
  · rintro (_ | e) <;> simp only [ρY, abs_zero] <;> linarith

/-- Tang's bound is cubic: `max{a²K/2, 2aKM, G} ≤ 400 (K+1)³`. -/
lemma Tmax_le : I.Tmax ≤ 400 * ((I.q : ℤ) + 1) ^ 3 := by
  have hq0 : (0 : ℤ) ≤ I.q := by positivity
  simp only [Tmax, h, a, M, G]
  refine max_le ?_ (max_le ?_ ?_) <;> nlinarith [sq_nonneg ((I.q : ℤ) + 1), mul_nonneg hq0 hq0,
    mul_nonneg (mul_nonneg hq0 hq0) hq0]

end X3C

/-- **Entry bound**: all output entries are at most `400 (K+1)³` in absolute value. -/
theorem tangReduce_entry_le (I : X3C) (i j : Fin (tangReduce I).1) :
    |(tangReduce I).2.1 i j| ≤ 400 * ((I.q : ℤ) + 1) ^ 3 ∧
      |(tangReduce I).2.2 i j| ≤ 400 * ((I.q : ℤ) + 1) ^ 3 := by
  have h400 : (2 : ℤ) ≤ 400 * ((I.q : ℤ) + 1) ^ 3 := by
    have : (1 : ℤ) ≤ ((I.q : ℤ) + 1) ^ 3 := one_le_pow₀ (by linarith [(I.q.cast_nonneg : (0:ℤ) ≤ I.q)])
    linarith
  by_cases hq : I.q = 0
  · revert i j; rw [tangReduce_q0 I hq]; intro i j; simp; linarith
  by_cases hc : I.Covered
  · revert i j; rw [tangReduce_main I hq hc]; intro i j
    exact ⟨(I.X_entry_le _ _).trans I.Tmax_le, (I.Y_entry_le _ _).trans I.Tmax_le⟩
  · revert i j; rw [tangReduce_unc I hq hc]; intro i j
    refine ⟨by simp; linarith, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [edge2] <;> linarith

/-- **Tang's `O(N³)`**: all output entries are at most `400 N³` in absolute value. -/
theorem tangReduce_entry_le_N (I : X3C) (i j : Fin (tangReduce I).1) :
    |(tangReduce I).2.1 i j| ≤ 400 * ((tangReduce I).1 : ℤ) ^ 3 ∧
      |(tangReduce I).2.2 i j| ≤ 400 * ((tangReduce I).1 : ℤ) ^ 3 := by
  by_cases hq : I.q = 0
  · revert i j; rw [tangReduce_q0 I hq]; intro i j; simp
  by_cases hc : I.Covered
  · have hN : (I.q : ℤ) + 1 ≤ (tangReduce I).1 := by
      rw [tangReduce_main I hq hc]; simp only [X3C.N]; push_cast; linarith
    have hpow : ((I.q : ℤ) + 1) ^ 3 ≤ ((tangReduce I).1 : ℤ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hN 3
    have := tangReduce_entry_le I i j
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · revert i j; rw [tangReduce_unc I hq hc]; intro i j
    refine ⟨by simp, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [edge2] <;> norm_num

end TangNP
