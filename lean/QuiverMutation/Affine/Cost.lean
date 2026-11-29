import QuiverMutation.Affine.Correct

/-!
# The cost of the affine macro (structural bounds)

Unit-cost model (`DecideCost.lean`): ticks count integer operations; oracle calls cost at most `Co` each
(`hO`). The bounds are explicit in the data the macro computes:

* `cost_tposC_le'`, `cost_flagC_le`, `cost_simP_le`, `cost_heightExpC_le` (linear in the height exponent `K`),
  `cost_blockC_le`, `cost_bisectC_le`;
* `raCost_le_T`: the cost of one random access for `0 ≤ t ≤ T` is at most `raCostT T`, which is linear in
  the word lengths, in `log₂ (T · |cv_j|)` and in the tail fuel;
* **`cost_fastC_le`**: the fast path costs at most `fastBound` — `preCost`, three flag tests, the height
  search, and `(nb + 1)` random accesses plus the block, with `nb = fastNb` the bisection length;
* `cost_compRun_le`, `cost_phase1_le`, `cost_naiveFinish_of_end`, **`cost_affMacro_le`**: when phase 1
  reaches the end (a T-position or exhaustion of `P`), the macro costs at most
  `n (n³ + n² + C) + cTp n Co + n³`, where `C` bounds one component run.

What is *not* proved here (see `AFFINE-LEAN-NOTES.md`): that phase 1 always reaches the end (completeness of
the fast path), and polynomial bounds on `K`, `fastNb`, the word lengths and `log₂ (U · |cv_j|)` in terms of
the input size and `X = log₂(h / h_min)`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n)

/-! ### Queries of the raw oracle (no specification needed) -/

section Raw

variable (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Co : ℕ} (hO : ∀ v : Vec n, (O.lin v).cost ≤ Co)

/-- The cost of the T-test. -/
def cTp (n Co : ℕ) : ℕ := 2 * n * n * n + n * (Co + 2 * n)

/-- The cost of the flag test. -/
def cFl (n Co : ℕ) : ℕ := cTp n Co + Co

lemma anyC_cost_le {α : Type} (l : List α) (p : α → Costed Bool) {c : ℕ} (hc : ∀ a, (p a).cost ≤ c) :
    (anyC l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [anyC]
  | cons x l ih =>
    simp only [anyC, Costed.cost_bind, Costed.cost_pure, List.length_cons]
    have := hc x
    nlinarith

include hO

lemma cost_tposC_le' (Γ : Fin n → Vec n) : (tposC O A S y Γ).cost ≤ cTp n Co := by
  unfold tposC cTp
  simp only [Costed.cost_bind, cost_tick]
  split_ifs
  · simp
  · have hlen : ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ)).length ≤ n :=
      (List.length_filter_le _ _).trans (by simp)
    have := anyC_cost_le ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ))
      (fun σ => do
        let s ← O.lin (posR A Γ y σ • Γ σ - Γ y)
        tick (2 * n)
        pure (decide (s ≠ SignType.neg))) (c := Co + 2 * n) (fun σ => by
      simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]
      have := hO (posR A Γ y σ • Γ σ - Γ y); omega)
    have h2 := Nat.mul_le_mul_right (Co + 2 * n) hlen
    omega

lemma cost_flagC_le (Γ : Fin n → Vec n) : (flagC A O S y Γ).cost ≤ cFl n Co := by
  unfold flagC cFl
  simp only [Costed.cost_bind, Costed.cost_pure]
  have h1 := cost_tposC_le' A O S y hO Γ
  have h2 := hO (Γ y)
  omega

lemma cost_simP_le (P : Finset (Fin n)) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n), (simP A O S P y f Γ).cost ≤ f * (cTp n Co + 2 * n * n * n) := by
  intro f
  induction f with
  | zero => intro Γ; simp [simP]
  | succ f ih =>
    intro Γ
    simp only [simP, Costed.cost_bind]
    have h1 := cost_tposC_le' A O S y hO Γ
    have h0 : cTp n Co ≤ (f + 1) * (cTp n Co + 2 * n * n * n) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos f))
    have hs : (f + 1) * (cTp n Co + 2 * n * n * n) = f * (cTp n Co + 2 * n * n * n) + (cTp n Co + 2 * n * n * n) := by ring
    split_ifs
    · simp only [Costed.cost_pure]; omega
    · rcases selC A P y Γ with _ | σ
      · simp only [Costed.cost_pure]; omega
      · simp only [Costed.cost_bind, cost_tick]
        have := ih (fireAt A Γ y σ)
        omega

lemma cost_blockC_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    ∀ (R : Fin m → LQ) (Γc : Fin n → Vec n) (f : ℕ),
      (blockC A O S y M c R Γc f).cost ≤ f * (2 * n * n + 4 * n + 4 * m + cFl n Co) := by
  intro R Γc f
  induction f generalizing R Γc with
  | zero => simp [blockC]
  | succ f ih =>
    simp only [blockC]
    rcases firstPos R with _ | a
    · simp
    · simp only [Costed.cost_bind, cost_tick]
      have h1 := cost_flagC_le A O S y hO (fireAt A Γc y (c a))
      have hs : (f + 1) * (2 * n * n + 4 * n + 4 * m + cFl n Co) = f * (2 * n * n + 4 * n + 4 * m + cFl n Co) + (2 * n * n + 4 * n + 4 * m + cFl n Co) := by ring
      split_ifs
      · simp only [Costed.cost_pure]; omega
      · have := ih (fireG M R a) (fireAt A Γc y (c a)); omega

end Raw

/-! ### The unfueled macro (its height search needs the oracle specification) -/

variable {φ : Fin n → ℝ} (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n) {Co : ℕ}
  (hO : ∀ v : Vec n, (O.lin v).cost ≤ Co)

include hO

lemma cost_heightExpC_le (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (heightExpC O y cs Γ).cost ≤
      cs.length * Co + ((heightExpC O y cs Γ).val + 1) * (cs.length * (Co + 3 * n)) := by
  have hsum : ∑ a : Fin cs.length, (O.lin (Γ (cs.get a))).cost ≤ cs.length * Co := by
    calc ∑ a : Fin cs.length, (O.lin (Γ (cs.get a))).cost ≤ ∑ _a : Fin cs.length, Co :=
          Finset.sum_le_sum fun a _ => hO _
      _ = cs.length * Co := by simp
  unfold heightExpC
  split_ifs with h
  · simp only
    have h2 : ∀ k, ∑ a : Fin cs.length, ((O.lin ((2 ^ k : ℤ) • Γ (cs.get a) - Γ y)).cost + 3 * n) ≤
        cs.length * (Co + 3 * n) := fun k => by
      calc _ ≤ ∑ _a : Fin cs.length, (Co + 3 * n) := Finset.sum_le_sum fun a _ => by
              have := hO ((2 ^ k : ℤ) • Γ (cs.get a) - Γ y); omega
        _ = cs.length * (Co + 3 * n) := by simp
    have h3 : ∑ k ∈ Finset.range (Nat.find (exists_expOK O y cs Γ h) + 1),
        ∑ a : Fin cs.length, ((O.lin ((2 ^ k : ℤ) • Γ (cs.get a) - Γ y)).cost + 3 * n) ≤
        (Nat.find (exists_expOK O y cs Γ h) + 1) * (cs.length * (Co + 3 * n)) := by
      calc _ ≤ ∑ _k ∈ Finset.range (Nat.find (exists_expOK O y cs Γ h) + 1), cs.length * (Co + 3 * n) :=
            Finset.sum_le_sum fun k _ => h2 k
        _ = _ := by simp
    omega
  · simp only; omega

omit hO in
lemma cost_bisectC_le {m : ℕ} (ra : ℚ → Option (EMat (Fin m))) (rc : ℚ → ℕ)
    (fl : EMat (Fin m) → Costed Bool) {Rb Cf : ℕ} {lo hi : ℚ}
    (hrc : ∀ t, lo ≤ t → t ≤ hi → rc t ≤ Rb) (hfl : ∀ X, (fl X).cost ≤ Cf) :
    ∀ k tL XL tR, lo ≤ tL → tL ≤ tR → tR ≤ hi →
      (bisectC ra rc fl k tL XL tR).cost ≤ k * (Rb + 4 + Cf) := by
  intro k
  induction k with
  | zero => intro tL XL tR _ _ _; simp [bisectC]
  | succ k ih =>
    intro tL XL tR h1 h2 h3
    simp only [bisectC, Costed.cost_bind, cost_tick]
    have hm1 : lo ≤ (tL + tR) / 2 := by linarith
    have hm2 : (tL + tR) / 2 ≤ hi := by linarith
    have hr := hrc _ hm1 hm2
    have hs : (k + 1) * (Rb + 4 + Cf) = k * (Rb + 4 + Cf) + (Rb + 4 + Cf) := by ring
    rcases ra ((tL + tR) / 2) with _ | Xm
    · simp only [Costed.cost_pure]; omega
    · simp only [Costed.cost_bind]
      have hf := hfl Xm
      split_ifs
      · have := ih tL XL ((tL + tR) / 2) h1 (by linarith) hm2; omega
      · have := ih ((tL + tR) / 2) Xm tR hm1 (by linarith) h3; omega

/-! ### Random access -/

omit hO in
/-- The cost of a random access with `0 ≤ t ≤ T`. -/
def raCostT {m : ℕ} (words : List (List (Fin m))) (cv : List ℚ) (fuel : ℕ) (T : ℚ) : ℕ :=
  ((words.zip cv).map fun wc =>
    (wc.1.length + 1) * 4 * m ^ 2 + (2 * Nat.log2 (⌈T * |wc.2|⌉₊ + 1) + 3) * 4 * m ^ 3).sum +
    4 * m ^ 2 + fuel * (4 * m ^ 2 + 4 * m)

omit hO in
lemma natAbs_round_le {t T c : ℚ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (round (t * c)).natAbs ≤ ⌈T * |c|⌉₊ + 1 := by
  have h1 := abs_sub_round (t * c)
  have h2 : |(round (t * c) : ℚ)| ≤ T * |c| + 1 := by
    have : |(round (t * c) : ℚ)| ≤ |t * c| + |t * c - round (t * c)| := by
      have := abs_sub_abs_le_abs_sub (round (t * c) : ℚ) (t * c)
      rw [abs_sub_comm] at this; linarith
    rw [abs_mul, abs_of_nonneg ht] at this
    have : t * |c| ≤ T * |c| := mul_le_mul_of_nonneg_right htT (abs_nonneg c)
    linarith
  have h3 : ((round (t * c)).natAbs : ℚ) ≤ T * |c| + 1 := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h2
  have h4 : T * |c| ≤ (⌈T * |c|⌉₊ : ℚ) := Nat.le_ceil _
  have : ((round (t * c)).natAbs : ℚ) ≤ ((⌈T * |c|⌉₊ + 1 : ℕ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

omit hO in
lemma raCost_le_T {m : ℕ} (words : List (List (Fin m))) (cv : List ℚ) (fuel : ℕ) {t T : ℚ}
    (ht : 0 ≤ t) (htT : t ≤ T) : raCost words cv fuel t ≤ raCostT words cv fuel T := by
  unfold raCost raCostT
  have key : ∀ l : List (List (Fin m) × ℚ),
      (l.map fun wc => (wc.1.length + 1) * 4 * m ^ 2 + (2 * Nat.log2 (round (t * wc.2)).natAbs + 3) * 4 * m ^ 3).sum ≤
      (l.map fun wc => (wc.1.length + 1) * 4 * m ^ 2 + (2 * Nat.log2 (⌈T * |wc.2|⌉₊ + 1) + 3) * 4 * m ^ 3).sum := by
    intro l
    induction l with
    | nil => simp
    | cons wc l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hl : Nat.log2 (round (t * wc.2)).natAbs ≤ Nat.log2 (⌈T * |wc.2|⌉₊ + 1) := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact Nat.log_mono_right (natAbs_round_le ht htT)
      have : (2 * Nat.log2 (round (t * wc.2)).natAbs + 3) * 4 * m ^ 3 ≤
          (2 * Nat.log2 (⌈T * |wc.2|⌉₊ + 1) + 3) * 4 * m ^ 3 := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      omega
  have := key (words.zip cv)
  omega

/-! ### The fast path -/

omit hO in
/-- The upper end `U` of the fast path. -/
def fastU {m : ℕ} (p b δ : Fin m → ℤ) (d : List (Fin m → ℤ)) (K : ℕ) : ℚ :=
  if lev p δ < 0 then 1 / (-(lev p δ : ℚ)) else max 0 (Ubig (vvec p b δ) d (2 ^ K + 1))

omit hO in
lemma fastU_nonneg {m : ℕ} (p b δ : Fin m → ℤ) (d : List (Fin m → ℤ)) (K : ℕ) : 0 ≤ fastU p b δ d K := by
  unfold fastU; split_ifs with hl
  · have : (0 : ℚ) < -(lev p δ : ℚ) := by exact_mod_cast neg_pos.2 hl
    exact (one_div_pos.2 this).le
  · exact le_max_left _ _

omit hO in
/-- **The cost bound of the fast path**, explicit in the data it computes: the height exponent `K`, the
upper end `U`, the bisection length `bisectLen U`, the shear words and coefficients (through `raCostT`). -/
def fastBound (Co : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) : ℕ :=
  if hm : 0 < cs.length then
    match shearData (compM A Γ cs) (kernelVec cs.length (compM A Γ cs)) ⟨0, hm⟩
        (classBound cs.length + 1) with
    | none => preCost n cs.length + cFl n Co
    | some sd =>
      let p := posV A Γ y cs
      let δ := kernelVec cs.length (compM A Γ cs)
      let b := chooseB p δ
      let K := (heightExpC O y cs Γ).val
      let U := fastU p b δ sd.d K
      let R := raCostT sd.words (basisCoeffs sd.d (vvec p b δ)) (tailFuel cs.length sd.k) U
      preCost n cs.length + 2 * cFl n Co + (cs.length * Co + (K + 1) * (cs.length * (Co + 3 * n))) +
        R + bisectLen U p b δ * (R + 4 + cFl n Co) +
        (classBound cs.length + 1) * (2 * n * n + 4 * n + 4 * cs.length + cFl n Co)
  else 0

theorem cost_fastC_le (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    (fastC A O S y cs Γ).cost ≤ fastBound A O y Co cs Γ := by
  unfold fastC fastBound
  by_cases hm : 0 < cs.length
  swap
  · simp only [dif_neg hm]; simp
  simp only [dif_pos hm]
  have hF0 := cost_flagC_le A O S y hO Γ
  by_cases hchk : (gcmCheck (compM A Γ cs) && connCheck (compM A Γ cs) &&
      nullCheck (compM A Γ cs) (kernelVec cs.length (compM A Γ cs))) = true
  swap
  · simp only [if_neg hchk, Costed.cost_pure]; split <;> omega
  simp only [if_pos hchk, Costed.cost_bind, cost_tick]
  by_cases hf0 : (flagC A O S y Γ).val = true
  · simp only [hf0, if_true, Costed.cost_pure]
    split <;> omega
  simp only [hf0, Bool.false_eq_true, if_false]
  rcases hsd : shearData (compM A Γ cs) (kernelVec cs.length (compM A Γ cs)) ⟨0, hm⟩
    (classBound cs.length + 1) with _ | sd
  · simp only [Costed.cost_pure]; omega
  simp only [Costed.cost_bind, cost_tick, Costed.val_bind]
  have hU0 := fastU_nonneg (posV A Γ y cs) (chooseB (posV A Γ y cs) (kernelVec cs.length (compM A Γ cs)))
    (kernelVec cs.length (compM A Γ cs)) sd.d (heightExpC O y cs Γ).val
  have hH := cost_heightExpC_le O y hO cs Γ
  generalize (heightExpC O y cs Γ).val = K at *
  generalize hδ : kernelVec cs.length (compM A Γ cs) = δ at *
  generalize hb : chooseB (posV A Γ y cs) δ = b at *
  have hUeq : (if lev (posV A Γ y cs) δ < 0 then 1 / (-(lev (posV A Γ y cs) δ : ℚ))
      else max 0 (Ubig (vvec (posV A Γ y cs) b δ) sd.d (2 ^ K + 1))) =
      fastU (posV A Γ y cs) b δ sd.d K := rfl
  rw [hUeq]
  generalize fastU (posV A Γ y cs) b δ sd.d K = U at *
  generalize basisCoeffs sd.d (vvec (posV A Γ y cs) b δ) = cv at *
  have hRU := raCost_le_T sd.words cv (tailFuel cs.length sd.k) hU0 le_rfl
  have hblk := cost_blockC_le A O S y hO (compM A Γ cs) cs.get
  split
  · simp only [Costed.cost_pure]; omega
  rename_i XU hXU
  simp only [Costed.cost_bind, Costed.val_bind]
  have hFU := cost_flagC_le A O S y hO (stateOf A Γ y cs XU)
  by_cases hfU : (flagC A O S y (stateOf A Γ y cs XU)).val = true
  swap
  · have hfU' : (flagC A O S y (stateOf A Γ y cs XU)).val = false := by simpa using hfU
    simp only [hfU', Bool.not_false, if_true, Costed.cost_pure]
    omega
  simp only [hfU, Bool.not_true, Bool.false_eq_true, if_false, Costed.cost_bind, Costed.val_bind]
  have hbis := cost_bisectC_le
    (fun t : ℚ => raC (compM A Γ cs) sd.words cv (tailFuel cs.length sd.k) t (Qfam (posV A Γ y cs) b δ t))
    (raCost sd.words cv (tailFuel cs.length sd.k)) (fun X => flagC A O S y (stateOf A Γ y cs X))
    (Rb := raCostT sd.words cv (tailFuel cs.length sd.k) U) (Cf := cFl n Co)
    (lo := 0) (hi := U) (fun t ht htU => raCost_le_T sd.words cv _ ht htU)
    (fun X => cost_flagC_le A O S y hO _) (bisectLen U (posV A Γ y cs) b δ) 0 1 U le_rfl hU0 le_rfl
  split
  · simp only [Costed.cost_pure]; omega
  · rename_i XL tR _
    have := hblk (actS XL (Qfam (posV A Γ y cs) b δ tR)) (stateOf A Γ y cs XL) (classBound cs.length + 1)
    omega

/-! ### The macro -/

lemma cost_compRun_le (cs : List (Fin n)) (Γ : Fin n → Vec n) {Cf : ℕ}
    (hfast : ∀ Γ' : Fin n → Vec n, (fastC A O S y cs Γ').cost ≤ Cf) :
    (compRun A O S y cs Γ).cost ≤ ((cs.length + 1) ^ 3 + 1) * (cTp n Co + 2 * n * n * n) + Cf := by
  unfold compRun
  simp only [Costed.cost_bind]
  have h1 := cost_simP_le A O S y hO cs.toFinset ((cs.length + 1) ^ 3 + 1) Γ
  split_ifs
  · simp only [Costed.cost_pure]; omega
  · simp only [Costed.cost_bind, Costed.cost_pure]
    have := hfast (simP A O S cs.toFinset y ((cs.length + 1) ^ 3 + 1) Γ).val.1
    omega

lemma cost_phase1_le (P : Finset (Fin n)) {Cc : ℕ}
    (hC : ∀ (Γ' : Fin n → Vec n) (cs : List (Fin n)), (compRun A O S y cs Γ').cost ≤ Cc) :
    ∀ (l : List (Fin n)) (Γ : Fin n → Vec n),
      (phase1 A O S y P l Γ).cost ≤ l.length * (n ^ 3 + n * n + Cc) := by
  intro l
  induction l with
  | nil => intro Γ; simp [phase1]
  | cons i l ih =>
    intro Γ
    simp only [phase1, Costed.cost_bind, cost_tick, List.length_cons]
    have h1 := hC Γ (compOf A Γ P i)
    have h2 := ih (compRun A O S y (compOf A Γ P i) Γ).val
    have hs : (l.length + 1) * (n ^ 3 + n * n + Cc) = l.length * (n ^ 3 + n * n + Cc) + (n ^ 3 + n * n + Cc) := by
      ring
    omega

/-- When the end is reached, the fallback costs one end test. -/
lemma cost_naiveFinish_of_end (P : Finset (Fin n)) {Γ : Fin n → Vec n} (hend : EndP A φ S P y Γ) :
    (naiveFinish A O S y P Γ).cost ≤ cTp n Co + n * n * n := by
  have he : (endC A O S y P Γ).val = true := by
    simp only [endC, Costed.val_bind, Costed.val_pure, Bool.or_eq_true, decide_eq_true_eq]
    rcases hend with h | h
    · exact Or.inl ((val_tposC_raw A O S y Γ).2 h)
    · exact Or.inr h
  unfold naiveFinish
  simp only [Costed.cost_bind, he, if_true, Costed.cost_pure, add_zero]
  unfold endC
  simp only [Costed.cost_bind, cost_tick, Costed.cost_pure, add_zero]
  have := cost_tposC_le' A O S y hO Γ
  omega

/-- **The cost of the affine macro when phase 1 reaches the end**: at most
`n (n³ + n² + C) + cTp n Co + n³`, where `C` bounds a component run (`cost_compRun_le`, `cost_fastC_le`). -/
theorem cost_affMacro_le (P : Finset (Fin n)) (Γ : Fin n → Vec n) {Cc : ℕ}
    (hC : ∀ (Γ' : Fin n → Vec n) (cs : List (Fin n)), (compRun A O S y cs Γ').cost ≤ Cc)
    (hend : EndP A φ S P y (phase1 A O S y P (nodesOf P) Γ).val) :
    (affMacro A O S y Γ P).cost ≤ n * (n ^ 3 + n * n + Cc) + cTp n Co + n * n * n := by
  unfold affMacro
  simp only [Costed.cost_bind]
  have h1 := cost_phase1_le A O S y hO P hC (nodesOf P) Γ
  have hlen : (nodesOf P).length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have h2 := Nat.mul_le_mul_right (n ^ 3 + n * n + Cc) hlen
  have h3 := cost_naiveFinish_of_end A O S y hO P hend
  omega

/-! ### Along the run -/

omit hO in
lemma compRun_reach' {P : Finset (Fin n)} {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hPS : P ⊆ S)
    (hpsd : PsdSpan A Γ P) {cs : List (Fin n)} (hcs : ∀ a, cs.get a ∈ P) :
    Reach A φ S y P Γ (compRun A O S y cs Γ).val :=
  (compRun_reach A O hF hPS hpsd hcs).mono A (fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a)

/-- Phase 1 costs at most `|l| (n³ + n² + C)` when every component run from a state reachable from `Γ₀`
costs at most `C`. -/
lemma cost_phase1_le' {P : Finset (Fin n)} (hPS : P ⊆ S) (Γ0 : Fin n → Vec n) {Cc : ℕ}
    (hC : ∀ Γ' : Fin n → Vec n, Reach A φ S y P Γ0 Γ' → ∀ cs : List (Fin n), (∀ a, cs.get a ∈ P) →
      (compRun A O S y cs Γ').cost ≤ Cc) :
    ∀ (l : List (Fin n)) (Γ : Fin n → Vec n), Frame A φ S y Γ → PsdSpan A Γ P →
      Reach A φ S y P Γ0 Γ → (phase1 A O S y P l Γ).cost ≤ l.length * (n ^ 3 + n * n + Cc) := by
  have hyP : ∀ {Γ : Fin n → Vec n}, Frame A φ S y Γ → y ∉ P := fun hF h => hF.yS (hPS h)
  intro l
  induction l with
  | nil => intro Γ _ _ _; simp [phase1]
  | cons i l ih =>
    intro Γ hF hpsd hr
    simp only [phase1, Costed.cost_bind, cost_tick, List.length_cons]
    have hcs := compOf_sub A Γ P i
    have h1 := hC Γ hr (compOf A Γ P i) hcs
    have hr' := compRun_reach' A O S y hF hPS hpsd (cs := compOf A Γ P i) hcs
    have h2 := ih _ (Frame.reach A hr' hF) (PsdSpan.reach A hr' (hyP hF) hpsd) (hr.trans A hr')
    have hs : (l.length + 1) * (n ^ 3 + n * n + Cc) =
        l.length * (n ^ 3 + n * n + Cc) + (n ^ 3 + n * n + Cc) := by ring
    omega

/-- **The cost of the affine macro along the run.** Under the hypotheses of `affMacro_spec`, if phase 1
reaches the end and every component run from a reachable state costs at most `C`, the macro costs at most
`n (n³ + n² + C) + cTp n Co + n³`. -/
theorem cost_affMacro_le' {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : Frame A φ S y Γ) (hpsd : PsdSpan A Γ P) {Cc : ℕ}
    (hC : ∀ Γ' : Fin n → Vec n, Reach A φ S y P Γ Γ' → ∀ cs : List (Fin n), (∀ a, cs.get a ∈ P) →
      (compRun A O S y cs Γ').cost ≤ Cc)
    (hend : EndP A φ S P y (phase1 A O S y P (nodesOf P) Γ).val) :
    (affMacro A O S y Γ P).cost ≤ n * (n ^ 3 + n * n + Cc) + cTp n Co + n * n * n := by
  unfold affMacro
  simp only [Costed.cost_bind]
  have h1 := cost_phase1_le' A O S y hO hPS Γ hC (nodesOf P) Γ hF hpsd (.refl _)
  have hlen : (nodesOf P).length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have h2 := Nat.mul_le_mul_right (n ^ 3 + n * n + Cc) hlen
  have h3 := cost_naiveFinish_of_end A O S y hO P hend
  omega

end Affine

end QuiverMutation
