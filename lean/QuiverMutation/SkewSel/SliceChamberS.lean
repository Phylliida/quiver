import QuiverMutation.SkewSel.SliceS
import QuiverMutation.SkewSel.TheoremAS
import QuiverMutation.AdjDescent.Slice
import QuiverMutation.SkewSel.ConjugacyS

/-!
# Slice chambers of a skew-symmetrizable matrix: triangular Euler matrix, mutation equivalence, weights

`IsSymz d B`, `B` upper labelled, `k` a section with frame `w` (`SecFrameS d B k w`), `σ = sort (secKey k)` the
topological order of the reflected quiver `Q_k = secQ B k`.

* `sliceChamberS`: the Euler Gram matrix of the frame `(w e_{σ a})_a` is `companionAtS d (secQ B k) σ`, the
  weighted companion of the upper labelled, `d ∘ σ`-symmetrizable `relabel σ (secQ B k)`;
  `isAcyclicGramS_companionS` and `quiverOfGramS_companionS` identify its Gram quiver.
* `secQ_mutEquivS`: `Q_k` is obtained from `B` by mutations at sinks and sources.
* `sum_abs_mul_le_traceS` (Lemma `trace`, species form): `Σ_{i<j} |b_ij b_ji| ≤ n + tr Φ`; `weights_leS`: every
  `|b_ij|` is at most this sum.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### Acyclic Gram matrices of weighted companions -/

lemma companionS_sub_symz (h : IsSymz d B) (a b : Fin n) :
    companionS d B b a - companionS d B a b = d a * B a b := by
  simp only [companionS]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg (Ne.symm hab.ne), if_neg (not_lt.2 hab.le), if_neg hab.ne, if_pos hab]; ring
  · simp [diag_zero_symz h]
  · rw [if_neg (Ne.symm hab.ne'), if_pos hab, if_neg hab.ne', if_neg (not_lt.2 hab.le), h.2 b a]; ring

lemma isAcyclicGramS_companionS (h : IsSymz d B) (hup : UpperLabelled B) :
    IsAcyclicGramS d (companionS d B) := by
  refine ⟨h.pos, fun a b hba => companionS_lower d B a b hba, fun a => by simp [companionS],
    fun a b hab => ?_, fun a b => ⟨B a b, companionS_sub_symz h a b⟩⟩
  simp only [companionS, if_neg hab.ne, if_pos hab]
  exact neg_nonpos.2 (mul_nonneg (h.pos a).le (hup a b hab))

lemma quiverOfGramS_companionS (h : IsSymz d B) :
    quiverOfGramS d (companionS d B) = B := by
  ext a b
  simp only [quiverOfGramS, companionS_sub_symz h]
  exact Int.mul_ediv_cancel_left _ (h.pos a).ne'

/-! ### The topological order of `Q_k` -/

lemma lt_of_pos_symz (h : IsSymz d B) (hup : UpperLabelled B) {i j : Fin n} (hij : 0 < B i j) : i < j := by
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact hlt
  · rw [diag_zero_symz h] at hij; exact absurd hij (lt_irrefl 0)
  · have := lower_nonpos h hup hlt; omega

lemma secKey_lt_of_secQS (h : IsSymz d B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) {c e : Fin n} (hq : 0 < secQ B k c e) : secKey k c < secKey k e := by
  have ht := secQ_arrowS h hk hq
  generalize hx : (k e, e) = x at ht
  generalize hy : (k c, c) = y at ht
  cases ht with
  | down m hij =>
    simp only [Prod.mk.injEq] at hx hy
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨h2, rfl⟩ := hy
    rw [secKey, secKey, Prod.Lex.toLex_lt_toLex]
    right; exact ⟨by simp only; omega, Fin.lt_def.1 (lt_of_pos_symz h hup hij)⟩
  | up m hij =>
    simp only [Prod.mk.injEq] at hx hy
    rw [secKey, secKey, Prod.Lex.toLex_lt_toLex]
    left; simp only; omega

/-- **Lemma 3.2(b), species form**: in the topological order of `Q_k`, the Euler Gram matrix of a frame is the
weighted companion of `relabel σ Q_k`, which is upper labelled and `d ∘ σ`-symmetrizable. -/
theorem sliceChamberS (h : IsSymz d B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) {w : Mat n} (hw : SecFrameS d B k w) :
    (colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a))ᵀ * companionS d B *
        colMat (fun a => w *ᵥ simple (Tuple.sort (secKey k) a)) =
      companionAtS d (secQ B k) (Tuple.sort (secKey k)) ∧
    IsSymz (d ∘ Tuple.sort (secKey k)) (relabel (Tuple.sort (secKey k)) (secQ B k)) ∧
    UpperLabelled (relabel (Tuple.sort (secKey k)) (secQ B k)) := by
  set σ := Tuple.sort (secKey k)
  have hmono : StrictMono (secKey k ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((secKey_injective k).comp σ.injective)
  have hQ := secQ_symz h k
  have hnn : ∀ a b, a < b → 0 ≤ secQ B k (σ a) (σ b) := by
    intro a b hab
    by_contra hc; push Not at hc
    have h' : 0 < secQ B k (σ b) (σ a) := (pos_iff_neg_symz hQ (σ b) (σ a)).2 hc
    have := secKey_lt_of_secQS h hup hk h'
    exact absurd (hmono hab) (not_lt.2 this.le)
  refine ⟨?_, isSymz_relabel hQ σ, fun a b hab => by simpa [relabel_apply] using hnn a b hab⟩
  ext a b
  rw [transpose_colMat_mul_mul_apply, hw.2.2]
  simp only [companionAtS, companionS, secES, relabel_apply, Function.comp_apply, σ.injective.eq_iff]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg hab.ne, if_neg hab.ne, if_pos hab]
    unfold pos; rw [max_eq_left (hnn a b hab)]
  · simp
  · rw [if_neg hab.ne', if_neg hab.ne', if_neg (not_lt.2 hab.le)]
    have : secQ B k (σ a) (σ b) ≤ 0 := by
      by_contra hc; push Not at hc
      have := (pos_iff_neg_symz hQ (σ a) (σ b)).1 hc
      have := hnn b a hab; omega
    unfold pos; rw [max_eq_right this]; simp

/-! ### Mutation equivalence -/

/-- Mutation at a sink or a source reverses the arrows at that vertex (species). -/
lemma mutate_sinkSourceS {e : Fin n → ℤ} {A : Mat n} (hA : IsSymz e A) {i : Fin n}
    (hi : (∀ j, 0 ≤ A i j) ∨ (∀ j, A i j ≤ 0)) :
    mutate i A = fun a b => if a = i ∨ b = i then -A a b else A a b := by
  ext a b
  unfold mutate
  split_ifs with hab
  · rfl
  · have hai : ∀ a, (0 ≤ A i a → A a i ≤ 0) ∧ (A i a ≤ 0 → 0 ≤ A a i) := fun a => by
      constructor
      · intro h1; by_contra h2; push Not at h2
        have := (pos_iff_neg_symz hA a i).1 h2; omega
      · intro h1; by_contra h2; push Not at h2
        have := (pos_iff_neg_symz hA i a).2 h2; omega
    rcases hi with hi | hi
    · have h1 : pos (A a i) = 0 := by unfold pos; have := (hai a).1 (hi a); rw [max_eq_right this]
      have h2 : pos (-A i b) = 0 := by unfold pos; have := hi b; rw [max_eq_right (by omega)]
      rw [h1, h2]; ring
    · have h1 : pos (A i b) = 0 := by unfold pos; have := hi b; rw [max_eq_right this]
      have h2 : pos (-A a i) = 0 := by unfold pos; have := (hai a).2 (hi a); rw [max_eq_right (by omega)]
      rw [h1, h2]; ring

/-- A move at `i` is the mutation of `Q_k` at `i`, a sink or source of `Q_k` (species). -/
lemma IsMove.secQ_mutateS (h : IsSymz d B) {k k' : Fin n → ℤ} {i : Fin n} (hm : IsMove B k k' i) :
    secQ B k' = mutate i (secQ B k) := by
  have hQ := secQ_symz h k
  have hii : secQ B k i i = 0 := by unfold secQ; simp [diag_zero_symz h]
  have habs : ∀ j, |secQ B k i j| = |B i j| := fun j => by unfold secQ; split_ifs <;> simp [abs_neg]
  have hsrc : (∀ j, 0 ≤ secQ B k i j) ∨ (∀ j, secQ B k i j ≤ 0) := by
    have hrow : ∀ j, j ≠ i → (k' i = k i + 1 → 0 ≤ secQ B k i j) ∧
        (k' i = k i - 1 → secQ B k i j ≤ 0) := by
      intro j hj
      obtain ⟨e1, e2⟩ := IsMove.eulerS (d := d) h hm hj
      constructor
      · intro hk'
        obtain ⟨h1, -⟩ := e1 hk'
        simp only [secES, if_neg (Ne.symm hj)] at h1
        have h1' : pos (secQ B k i j) = |B i j| := by
          have := (h.pos i).ne'
          apply mul_left_cancel₀ this; linarith
        by_contra hc; push Not at hc
        have : pos (secQ B k i j) = 0 := by unfold pos; rw [max_eq_right hc.le]
        rw [this, ← habs] at h1'
        have := abs_eq_zero.1 h1'.symm; omega
      · intro hk'
        obtain ⟨h1, -⟩ := e2 hk'
        simp only [secES, if_neg (Ne.symm hj)] at h1
        have h1' : pos (secQ B k i j) = 0 := by
          have := (h.pos i).ne'
          have h2 : d i * pos (secQ B k i j) = 0 := by linarith
          exact (mul_eq_zero.1 h2).resolve_left this
        by_contra hc; push Not at hc
        have : pos (secQ B k i j) = secQ B k i j := by unfold pos; rw [max_eq_left hc.le]
        omega
    rcases hm.2.2 with hk | hk
    · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
      left; intro j
      by_cases hj : j = i
      · rw [hj, hii]
      · exact (hrow j hj).1 hki
    · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
      right; intro j
      by_cases hj : j = i
      · rw [hj, hii]
      · exact (hrow j hj).2 hki
  rw [mutate_sinkSourceS hQ hsrc]
  ext a b
  have hne : ∀ c, c ≠ i → k' c = k c := fun c hc => hm.eq_of_ne hc
  have key : ∀ c, secQ B k' i c = -secQ B k i c ∧ secQ B k' c i = -secQ B k c i := by
    intro c
    by_cases hc : c = i
    · subst hc; unfold secQ; simp [diag_zero_symz h]
    obtain ⟨h1, h2⟩ := IsMove.levelsS h hm (b := c)
    unfold secQ
    rw [hne c hc]
    rcases lt_trichotomy (B i c) 0 with hlt | hz | hgt
    · have hci : 0 < B c i := (pos_iff_neg_symz h c i).2 hlt
      obtain ⟨-, hl⟩ := h1 hci
      rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; simp
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), neg_neg]; simp
    · have hci : B c i = 0 := (zero_iff_symz h i c).1 hz
      simp [hz, hci]
    · obtain ⟨-, hl⟩ := h2 hgt
      rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; simp
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), neg_neg]; simp
  by_cases hab : a = i ∨ b = i
  · rw [if_pos hab]
    rcases hab with rfl | rfl
    · exact (key b).1
    · exact (key a).2
  · rw [if_neg hab]
    push Not at hab
    unfold secQ; rw [hne a hab.1, hne b hab.2]

/-- `Q_k` is obtained from `B` by reflections at sinks and sources (species). -/
theorem secQ_mutEquivS (h : IsSymz d B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) : ∃ ks : List (Fin n), mutateSeq ks B = secQ B k :=
  section_inductionS (P := fun k => ∃ ks : List (Fin n), mutateSeq ks B = secQ B k) h hup
    (isSection_zero B) ⟨[], by rw [secQ_zero]; rfl⟩
    (fun k k' i hm ⟨ks, hks⟩ => ⟨ks ++ [i], by
      rw [mutateSeq_append, hks, IsMove.secQ_mutateS h hm]; rfl⟩) hk

/-! ### The trace bound -/

/-- **Lemma `trace`, species form**: `Σ_{i<j} |b_ij b_ji| ≤ n + tr Φ` for `Φ = coxUnitS B`. -/
theorem sum_abs_mul_le_traceS (h : IsSymz d B) (hup : UpperLabelled B) :
    ∑ i, ∑ j, (if i < j then |B i j * B j i| else 0) ≤ n + trace (coxUnitS B).val := by
  set X := companionInv B
  set V := companion (dualExchangeS B)
  have htr : trace (coxUnitS B).val = -∑ i, ∑ j, X i j * V i j := by
    rw [coxUnitS_val, trace_neg]; simp [trace, mul_apply, X, V]
  have hterm : ∀ i j, X i j * V i j ≤
      (if i = j then 1 else 0) - (if i < j then |B i j * B j i| else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · have h1 := companionInv_ge hup hlt
      have h2 := hup i j hlt
      have h3 := lower_nonpos h hup hlt
      simp only [V, companion, dualExchangeS, neg_apply, transpose_apply, neg_neg, if_neg hlt.ne, if_pos hlt]
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h2 h3)]
      nlinarith
    · simp [V, companion, X, companionInv_diag]
    · simp [V, companion, hlt.ne', not_lt_of_gt hlt]
  have hsum : ∑ i, ∑ j, X i j * V i j ≤
      ∑ i, ∑ j, ((if i = j then 1 else 0) - (if i < j then |B i j * B j i| else 0)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rw [htr]
  linarith

/-- Every weight is at most `Σ_{i<j} |b_ij b_ji|`. -/
lemma weights_leS (h : IsSymz d B) {T : ℕ}
    (hsum : ∑ i, ∑ j, (if i < j then |B i j * B j i| else 0) ≤ (T : ℤ)) (i j : Fin n) :
    |B i j| ≤ T := by
  have hnn : ∀ i j : Fin n, 0 ≤ (if i < j then |B i j * B j i| else 0) := by
    intro i j; split_ifs <;> positivity
  have hone : ∀ i j : Fin n, i < j → |B i j * B j i| ≤ T := by
    intro i j hij
    calc |B i j * B j i| = (if i < j then |B i j * B j i| else 0) := by rw [if_pos hij]
      _ ≤ ∑ j', (if i < j' then |B i j' * B j' i| else 0) :=
          Finset.single_le_sum (f := fun j' => if i < j' then |B i j' * B j' i| else 0)
            (fun j' _ => hnn i j') (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', (if i' < j' then |B i' j' * B j' i'| else 0) :=
          Finset.single_le_sum (f := fun i' => ∑ j', (if i' < j' then |B i' j' * B j' i'| else 0))
            (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)
      _ ≤ T := hsum
  have hle : ∀ x y : ℤ, (x ≠ 0 ↔ y ≠ 0) → |x| ≤ |x * y| := by
    intro x y hxy
    by_cases hx : x = 0
    · simp [hx]
    · rw [abs_mul]
      have : 1 ≤ |y| := Int.one_le_abs ((hxy.1 hx))
      nlinarith [abs_nonneg x]
  have hiff : ∀ i j, (B i j ≠ 0 ↔ B j i ≠ 0) := fun i j => (zero_iff_symz h i j).not
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact (hle _ _ (hiff i j)).trans (hone i j hlt)
  · rw [diag_zero_symz h, abs_zero]; positivity
  · have := hone j i hlt
    rw [mul_comm] at this
    exact (hle _ _ (hiff i j)).trans this

end QuiverMutation.SkewSel
