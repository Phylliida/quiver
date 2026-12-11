import QuiverMutation.SkewUG.MCostS

/-!
# The cost of the symmetrizable fueled affine macro (SKEWAFF2)

Template: `Affine/CostF.lean`. Continues `MCostS.lean`.

* `bisectLen_le`: after the check `nullOK` (`δ > 0`, `Σ δ ≤ Dcap`) and with positions `|p_j| ≤ Pb`, the
  bisection has at most `kBS n X Pb` steps;
* `cost_fastBS_le`; the budget invariant along the macro (`simPBS_WB`, `blockBS_WB`, `fastBS_WB`, `compRunBS_WB`);
* **`cost_affMacroFS_le`**: on every input with entries `≤ E`, pairing entries `≤ a`, and oracle calls on vectors
  with entries `≤ VwS n a (E (2^X+1))` costing `≤ Co`, the macro takes at most `CFS n a E X Co` steps.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The length of the bisection -/

/-- The bound on the upper end `U`. -/
def UBS (n X : ℕ) : ℕ := (2 ^ X + 1) * Kper n * (2 * Dcap n) + 3

/-- The bound on `sepBoundS`. -/
def HBS (n Pb : ℕ) : ℕ := n * (4 * Dcap n * Pb) * (1 + 4 * (n + 1) ^ 10) + 1

/-- The bound on the bisection length. -/
def kBS (n X Pb : ℕ) : ℕ := Nat.size (UBS n X * HBS n Pb) + 1

lemma Kper_mono {m n : ℕ} (h : m ≤ n) : Kper m ≤ Kper n := by
  unfold Kper; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma Dcap_mono {m n : ℕ} (h : m ≤ n) : Dcap m ≤ Dcap n := by
  unfold Dcap; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

attribute [local irreducible] Dcap Kper

lemma bisectLen_le {m : ℕ} (hmn : m ≤ n) {p b δ : Fin m → ℤ} (hδ : ∀ a, 0 < δ a) (hsum : ∑ a, δ a ≤ (Dcap m : ℤ))
    (hb : ∀ j, 0 < b j ∧ b j ≤ 2) {Pb : ℕ} (hp : ∀ j, |p j| ≤ (Pb : ℤ)) (X : ℕ) (i0 : Fin m) :
    bisectLenS (upperS X p b δ i0) (sepBoundS p b δ) ≤ kBS n X Pb := by
  have hD : (Dcap m : ℤ) ≤ Dcap n := by exact_mod_cast Dcap_mono hmn
  have hbd0 : 0 ≤ bdel b δ := Finset.sum_nonneg fun j _ => (mul_pos (hb j).1 (hδ j)).le
  have hbd : bdel b δ ≤ 2 * Dcap n := by
    have : bdel b δ ≤ ∑ j, 2 * δ j := Finset.sum_le_sum fun j _ => by nlinarith [(hb j).2, hδ j]
    rw [← Finset.mul_sum] at this; linarith
  have hl : |lev p δ| ≤ Dcap n * Pb := by
    unfold lev
    calc |∑ j, δ j * p j| ≤ ∑ j, |δ j * p j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, δ j * Pb := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_pos (hδ j)]; exact mul_le_mul_of_nonneg_left (hp j) (hδ j).le
      _ = (∑ j, δ j) * Pb := by rw [Finset.sum_mul]
      _ ≤ Dcap n * Pb := mul_le_mul_of_nonneg_right (hsum.trans hD) (by positivity)
  have hDv : ∀ j, |Dv p b δ j| ≤ 4 * Dcap n * Pb := by
    intro j
    unfold Dv
    calc |bdel b δ * p j - lev p δ * b j| ≤ |bdel b δ * p j| + |lev p δ * b j| := abs_sub _ _
      _ = bdel b δ * |p j| + |lev p δ| * b j := by
          rw [abs_mul, abs_mul, abs_of_nonneg hbd0, abs_of_pos (hb j).1]
      _ ≤ 2 * Dcap n * Pb + Dcap n * Pb * 2 := by
          have h1 := hp j; have h2 := (hb j).2; have h3 := (hb j).1
          have h4 : (0 : ℤ) ≤ Pb := by positivity
          have h5 : (0 : ℤ) ≤ |lev p δ| := abs_nonneg _
          nlinarith
      _ = 4 * Dcap n * Pb := by ring
  have hH : sepBoundS p b δ ≤ (HBS n Pb : ℤ) := by
    unfold sepBoundS HBS
    have h1 : ∑ j, |Dv p b δ j| ≤ (n : ℤ) * (4 * Dcap n * Pb) := by
      calc ∑ j, |Dv p b δ j| ≤ ∑ _j : Fin m, (4 * Dcap n * Pb : ℤ) := Finset.sum_le_sum fun j _ => hDv j
        _ = (m : ℤ) * (4 * Dcap n * Pb) := by simp
        _ ≤ (n : ℤ) * (4 * Dcap n * Pb) := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by positivity)
    have h2 : (1 + 4 * ((m : ℤ) + 1) ^ 10) ≤ 1 + 4 * ((n : ℤ) + 1) ^ 10 := by
      have : ((m : ℤ) + 1) ^ 10 ≤ ((n : ℤ) + 1) ^ 10 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) _
      linarith
    push_cast
    have h0 : (0 : ℤ) ≤ ∑ j, |Dv p b δ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have h3 : (0 : ℤ) ≤ 1 + 4 * ((m : ℤ) + 1) ^ 10 := by
      have := pow_nonneg (show (0 : ℤ) ≤ (m : ℤ) + 1 by omega) 10; linarith
    have h4 : (0 : ℤ) ≤ (n : ℤ) * (4 * Dcap n * Pb) :=
      mul_nonneg (Int.natCast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _))
    have := mul_le_mul h1 h2 h3 h4
    linarith
  have hH0 : (0 : ℤ) ≤ sepBoundS p b δ := by
    unfold sepBoundS
    have h0 : (0 : ℤ) ≤ ∑ j, |Dv p b δ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have h3 : (0 : ℤ) ≤ 1 + 4 * ((m : ℤ) + 1) ^ 10 := by
      have := pow_nonneg (show (0 : ℤ) ≤ (m : ℤ) + 1 by omega) 10; linarith
    have := mul_nonneg h0 h3
    linarith
  have hU0 : 0 ≤ upperS X p b δ i0 := by
    unfold upperS
    split_ifs with hl'
    · have : (0 : ℚ) < -(lev p δ : ℚ) := by exact_mod_cast neg_pos.2 hl'
      positivity
    · refine div_nonneg ?_ (abs_nonneg _)
      have : (0 : ℤ) ≤ (2 ^ X + 1) * Kper m * bdel b δ + 3 := by positivity
      exact_mod_cast this
  have hU : upperS X p b δ i0 ≤ (UBS n X : ℚ) := by
    have hUB1 : (1 : ℚ) ≤ UBS n X := by
      have : 1 ≤ UBS n X := by unfold UBS; omega
      exact_mod_cast this
    unfold upperS
    split_ifs with hl'
    · have : (1 : ℚ) ≤ -(lev p δ : ℚ) := by
        have : (1 : ℤ) ≤ -lev p δ := by omega
        exact_mod_cast this
      calc 1 / (-(lev p δ : ℚ)) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
        _ ≤ _ := hUB1
    · have hnum : ((2 ^ X + 1) * Kper m * bdel b δ + 3 : ℤ) ≤ (UBS n X : ℤ) := by
        unfold UBS; push_cast
        have hK : (Kper m : ℤ) ≤ Kper n := by exact_mod_cast Kper_mono hmn
        have h1 : (0 : ℤ) ≤ 2 ^ X + 1 := by positivity
        have : (2 ^ X + 1 : ℤ) * Kper m * bdel b δ ≤ (2 ^ X + 1) * Kper n * (2 * Dcap n) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hK h1) hbd hbd0 (by positivity)
        linarith
      have hnumq : (((2 ^ X + 1) * Kper m * bdel b δ + 3 : ℤ) : ℚ) ≤ (UBS n X : ℚ) := by exact_mod_cast hnum
      have hnn : (0 : ℚ) ≤ (((2 ^ X + 1) * Kper m * bdel b δ + 3 : ℤ) : ℚ) := by
        have : (0 : ℤ) ≤ (2 ^ X + 1) * Kper m * bdel b δ + 3 := by positivity
        exact_mod_cast this
      rcases eq_or_ne (Dv p b δ i0) 0 with h0 | h0
      · rw [h0]; simp only [Int.cast_zero, abs_zero, div_zero]; exact_mod_cast Nat.zero_le _
      · have h1 : (1 : ℚ) ≤ |(Dv p b δ i0 : ℚ)| := by
          have : (1 : ℤ) ≤ |Dv p b δ i0| := Int.one_le_abs h0
          exact_mod_cast this
        calc _ ≤ (((2 ^ X + 1) * Kper m * bdel b δ + 3 : ℤ) : ℚ) := div_le_self hnn h1
          _ ≤ _ := hnumq
  unfold bisectLenS kBS
  apply Nat.add_le_add_right
  apply Nat.size_le_size
  apply Nat.ceil_le.2
  have hHq : ((sepBoundS p b δ : ℤ) : ℚ) ≤ (HBS n Pb : ℚ) := by exact_mod_cast hH
  have hH0q : (0 : ℚ) ≤ ((sepBoundS p b δ : ℤ) : ℚ) := by exact_mod_cast hH0
  push_cast
  exact mul_le_mul hU hHq hH0q (by positivity)


/-! ### The budget along the macro -/

section Budget

variable (G : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Γin : Fin n → Vec n} {E X : ℕ}
  (hin : ∀ i, SmallV E (Γin i))

include hin

lemma simPBS_WB (P : Finset (Fin n)) (hPy : ∀ σ ∈ P, σ ≠ y) :
    ∀ (F b : ℕ) (Γ : Fin n → Vec n), WB y Γin E X Γ b →
      WB y Γin E X (simPBS G O S y P F b Γ).val.1 (simPBS G O S y P F b Γ).val.2.2 ∧
        (simPBS G O S y P F b Γ).val.2.2 ≤ b := by
  intro F
  induction F with
  | zero => intro b Γ hW; exact ⟨hW, le_rfl⟩
  | succ F ih =>
    intro b Γ hW
    simp only [simPBS, Costed.val_bind]
    rcases ht : (tposCS G O S y Γ).val with _ | _
    · simp only [Bool.false_eq_true, if_false]
      rcases hs : selCS G y P Γ with _ | σ
      · exact ⟨hW, le_rfl⟩
      · obtain ⟨hσ, hp⟩ := selCS_some hs
        simp only [Costed.val_bind]
        by_cases hb : (posS G Γ y σ).toNat ≤ b
        · rw [if_pos hb]
          obtain ⟨h1, h2⟩ := ih _ _ (WB.fireS hin hW (hPy σ hσ) hp hb)
          exact ⟨h1, by omega⟩
        · rw [if_neg hb]; exact ⟨hW, le_rfl⟩
    · exact ⟨hW, le_rfl⟩

omit hin in
lemma flagXS_budget {bud : ℕ} {Γ : Fin n → Vec n} {cs : List (Fin n)} {T : Fin cs.length → ℤ}
    (h : (flagXS G O S y bud Γ cs T).val = false) : firedSumS T ≤ bud := by
  unfold flagXS at h
  simp only [Costed.val_bind] at h
  split_ifs at h with hb
  exact hb

lemma blockBS_WB {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) (hc : ∀ a, c a ≠ y) :
    ∀ (f : ℕ) (ph βh : Fin m → ℤ) (Γc : Fin n → Vec n) (rem used : ℕ) (r : (Fin n → Vec n) × ℕ),
      WB y Γin E X Γc rem → (blockBS G O S y M c ph βh Γc rem used f).val = some r →
        used ≤ r.2 ∧ r.2 ≤ rem + used ∧ WB y Γin E X r.1 (rem + used - r.2) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; simp [blockBS] at h
  | succ f ih =>
    intro ph βh Γc rem used r hW h
    simp only [blockBS] at h
    split at h
    · simp at h
    · rename_i a _
      simp only [Costed.val_bind] at h
      by_cases hv : 0 < posS G Γc y (c a) ∧ (posS G Γc y (c a)).toNat ≤ rem
      · rw [if_pos hv] at h
        simp only [Costed.val_bind] at h
        have hW2 := WB.fireS hin hW (hc a) hv.1 hv.2
        split_ifs at h
        · simp only [Costed.val_pure, Option.some.injEq] at h
          subst h
          refine ⟨by omega, by omega, ?_⟩
          have e : rem + used - (used + (posS G Γc y (c a)).toNat) = rem - (posS G Γc y (c a)).toNat := by omega
          rw [e]; exact hW2
        · obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ _ hW2 h
          refine ⟨by omega, by omega, ?_⟩
          have e : rem - (posS G Γc y (c a)).toNat + (used + (posS G Γc y (c a)).toNat) - r.2 =
            rem + used - r.2 := by omega
          rw [e] at h3; exact h3
      · rw [if_neg hv] at h
        simp only [Costed.val_pure, Option.some.injEq] at h
        subst h
        exact ⟨le_rfl, by omega, by simpa using hW⟩

end Budget


section Budget2

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ}

lemma spowTot_zero_fst {w : List (Fin m)} {q : Fin m → ℤ} {r : (Fin m → ℤ) × (Fin m → ℤ)}
    (h : spowTot R w 0 q = some r) : r.1 = 0 := by
  unfold spowTot at h
  rw [if_pos le_rfl] at h
  unfold powTot at h
  simp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  simp

lemma prefix_zero_fst (W : Fin (m - 1) → List (Fin m)) :
    ∀ (L : List (Fin (m - 1))) (acc : Option ((Fin m → ℤ) × (Fin m → ℤ) × (Fin m → ℤ))),
      (∀ t, acc = some t → t.1 = 0) → ∀ r, L.foldl (fun acc a => acc.bind fun t =>
        (spowTot R (W a) ((0 : Fin (m - 1) → ℤ) a) t.2.1).bind fun r =>
          (spowTot R (W a) ((0 : Fin (m - 1) → ℤ) a) t.2.2).map fun r' => (t.1 + r.1, r.2, r'.2)) acc = some r →
        r.1 = 0 := by
  intro L
  induction L with
  | nil => intro acc hacc r h; exact hacc r h
  | cons a L ih =>
    intro acc hacc r h
    simp only [List.foldl_cons] at h
    refine ih _ ?_ r h
    intro t ht
    rcases acc with _ | t0
    · simp at ht
    · simp only [Option.bind_some] at ht
      obtain ⟨r1, hr1, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨r2, hr2, rfl⟩ := Option.map_eq_some_iff.1 ht
      simp only [Pi.zero_apply] at hr1
      rw [hacc t0 rfl, spowTot_zero_fst hr1, add_zero]

lemma pushW_one {W : Fin (m - 1) → List (Fin m)} {q : Fin m → ℤ} {r : (Fin m → ℤ) × (Fin m → ℤ)}
    (h : pushW R W CW.one q = some r) : r.1 = 0 := by
  unfold pushW at h
  obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold prefixTot at hr0
  have := prefix_zero_fst (R := R) W _ _ (fun t ht => by
    simp only [Option.some.injEq] at ht; rw [← ht]) r0 hr0
  simp [this, CW.one, regG]

end Budget2

section Budget3

variable (G : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Γin : Fin n → Vec n} {E X : ℕ}
  (hin : ∀ i, SmallV E (Γin i))

include hin

lemma fastCore_WB {bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hW : WB y Γin E X Γ bud)
    (hcs : ∀ a, cs.get a ≠ y) (W : Fin (cs.length - 1) → List (Fin cs.length)) (kk : Fin (cs.length - 1) → ℤ)
    (b p δ : Fin cs.length → ℤ) (cvS : Fin (cs.length - 1) → ℚ) (fuel : ℕ) (U : ℚ)
    {r : (Fin n → Vec n) × ℕ} (h : (fastCore G O S y bud cs Γ W kk b p δ cvS fuel U).val = some r) :
    r.2 ≤ bud ∧ WB y Γin E X r.1 (bud - r.2) := by
  rw [fastCore_eq] at h
  simp only [Costed.val_bind] at h
  rcases hU : raWS (compRS G Γ cs) W kk cvS b p δ fuel U with _ | XU
  · rw [hU] at h; simp at h
  rw [hU] at h
  simp only [Costed.val_bind] at h
  by_cases hf : (flOfS G O S y bud cs Γ W p XU).val = true
  · rw [hf] at h
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind] at h
    have hinv := bisectS_inv (raWS (compRS G Γ cs) W kk cvS b p δ fuel) (rcS n) (flOfS G O S y bud cs Γ W p)
      (fun _ XL _ => (flOfS G O S y bud cs Γ W p XL).val = false ∨ XL = CW.one)
      (fun _ _ _ _ hI _ _ => hI) (fun _ _ _ Xm _ _ hf' => Or.inl hf')
    rcases hb : (bisectS (raWS (compRS G Γ cs) W kk cvS b p δ fuel) (rcS n) (flOfS G O S y bud cs Γ W p)
      (bisectLenS U (sepBoundS p b δ)) 0 CW.one U).val with _ | ⟨tL, XL, tR⟩
    · rw [hb] at h; simp at h
    rw [hb] at h
    simp only at h
    have hleft := hinv _ _ _ _ _ (Or.inr rfl) hb
    simp only at hleft
    unfold tailOfS at h
    rcases hpL : pushW (compRS G Γ cs) W XL p with _ | rL
    · simp [hpL] at h
    rcases hpP : pushW (compRS G Γ cs) W XL (famP p b δ tR) with _ | rP
    · simp [hpL, hpP] at h
    rcases hpB : pushW (compRS G Γ cs) W XL (fun j => -b j) with _ | rB
    · simp [hpL, hpP, hpB] at h
    simp only [hpL, hpP, hpB] at h
    have hbud : firedSumS rL.1 ≤ bud := by
      rcases hleft with h' | h'
      · unfold flOfS at h'; rw [hpL] at h'; exact flagXS_budget G O S y h'
      · subst h'; rw [pushW_one hpL]; simp [firedSumS]
    obtain ⟨h1, h2, h3⟩ := blockBS_WB G O S y hin (compRS G Γ cs).transpose cs.get hcs _ _ _ _ _ _ _
      (WB.stateOfS hin hW hcs hbud) h
    have e : bud - firedSumS rL.1 + firedSumS rL.1 = bud := by omega
    rw [e] at h2 h3
    exact ⟨h2, h3⟩
  · have hf' : (flOfS G O S y bud cs Γ W p XU).val = false := by simpa using hf
    rw [hf'] at h
    simp only [Bool.not_false, if_true, Costed.val_pure] at h
    rcases hpU : pushW (compRS G Γ cs) W XU p with _ | rU
    · simp [hpU] at h
    simp only [hpU] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    have hbud : firedSumS rU.1 ≤ bud := by
      unfold flOfS at hf'; rw [hpU] at hf'; exact flagXS_budget G O S y hf'
    exact ⟨hbud, WB.stateOfS hin hW hcs hbud⟩

lemma fastBS_WB {X' bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hW : WB y Γin E X Γ bud)
    (hcs : ∀ a, cs.get a ≠ y) {r : (Fin n → Vec n) × ℕ} (h : (fastBS G O S y X' bud cs Γ).val = some r) :
    r.2 ≤ bud ∧ WB y Γin E X r.1 (bud - r.2) := by
  unfold fastBS at h
  by_cases hm : 0 < cs.length
  swap
  · rw [dif_neg hm] at h; simp at h
  rw [dif_pos hm] at h
  simp only [Costed.val_bind] at h
  split_ifs at h
  all_goals first
    | (simp only [Costed.val_pure, Option.some.injEq] at h; subst h; exact ⟨Nat.zero_le _, by simpa using hW⟩)
    | (exact fastCore_WB G O S y hin hW hcs _ _ _ _ _ _ _ _ h)
    | (simp at h)

lemma compRunBS_WB {X' bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hW : WB y Γin E X Γ bud)
    (hcs : ∀ a, cs.get a ≠ y) :
    WB y Γin E X (compRunBS G O S y X' bud cs Γ).val.1 (compRunBS G O S y X' bud cs Γ).val.2 ∧
      (compRunBS G O S y X' bud cs Γ).val.2 ≤ bud := by
  have hPy : ∀ σ ∈ cs.toFinset, σ ≠ y := fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a
  obtain ⟨h1, h2⟩ := simPBS_WB G O S y hin cs.toFinset hPy ((cs.length + 1) ^ 8 + 1) bud Γ hW
  unfold compRunBS
  simp only [Costed.val_bind]
  split_ifs
  · exact ⟨h1, h2⟩
  · simp only [Costed.val_bind]
    rcases ho : (fastBS G O S y X' (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.2.2 cs
      (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.1).val with _ | ⟨Γ2, used⟩
    · exact ⟨h1, h2⟩
    · obtain ⟨g1, g2⟩ := fastBS_WB G O S y hin h1 hcs ho
      simp only [Costed.val_pure]
      exact ⟨g2, by simp only at g1 ⊢; omega⟩

end Budget3


/-! ### The cost of the macro -/

/-- The entry bound of states within the budget. -/
def WS (E X : ℕ) : ℕ := E * (2 ^ X + 1)

/-- The bound on positions. -/
def PbS (n a E X : ℕ) : ℕ := 2 * (n * n * a * WS E X * WS E X)

/-- The cost of the fast path. -/
def cFastBS (n a E X Co : ℕ) : ℕ := cFastS n + 4 * n * n * n + cFlS n Co + cCoreS n n (kBS n X (PbS n a E X)) Co

/-- The cost of one component. -/
def cCompS (n a E X Co : ℕ) : ℕ := ((n + 1) ^ 8 + 1) * (cTpS n Co + 4 * n * n * n + 4) + cFastBS n a E X Co

/-- **The cost bound of the macro.** -/
def CFS (n a E X Co : ℕ) : ℕ := n * (4 * n ^ 5 + n * n + cCompS n a E X Co)

lemma cCoreS_mono {m : ℕ} (h : m ≤ n) (k Co : ℕ) : cCoreS n m k Co ≤ cCoreS n n k Co := by
  unfold cCoreS
  have h1 : (m + 1) ^ 10 ≤ (n + 1) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h2 : k * (rcS n + 4 + (2 * m + 2 + cFlS n Co)) ≤ k * (rcS n + 4 + (2 * n + 2 + cFlS n Co)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : ((m + 1) ^ 10 + 1) * (4 * n * n + 8 * m + 8 + cFlS n Co) ≤
      ((n + 1) ^ 10 + 1) * (4 * n * n + 8 * n + 8 + cFlS n Co) := Nat.mul_le_mul (by omega) (by omega)
  omega

section Cost

variable (G : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Co a : ℕ} {Γin : Fin n → Vec n} {E X : ℕ}
  (hO : ∀ v : Vec n, SmallV (VwS n a (E * (2 ^ X + 1))) v → (O.lin v).cost ≤ Co)
  (hG : ∀ i j, |G i j| ≤ (a : ℤ)) (hin : ∀ i, SmallV E (Γin i))

include hO hG hin

lemma cost_fastBS_le {bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hW : WB y Γin E X Γ bud)
    (hcs : ∀ a, cs.get a ≠ y) (hmn : cs.length ≤ n) :
    (fastBS G O S y X bud cs Γ).cost ≤ cFastBS n a E X Co := by
  unfold fastBS cFastBS
  by_cases hm : 0 < cs.length
  swap
  · rw [dif_neg hm]; simp
  rw [dif_pos hm]
  simp only [Costed.cost_bind, cost_tick]
  have h1 := cost_flagCS_WB G O S y hO hG hin hW
  split_ifs with h2 h3 h4 h5
  · simp only [Costed.cost_pure]; omega
  · simp only [Costed.cost_pure]; omega
  · simp only [Costed.cost_pure]; omega
  · have hok : nullOK (compRS G Γ cs) (nullV (compRS G Γ cs)) = true := by simpa using h4
    simp only [nullOK, decide_eq_true_eq] at hok
    have hp : ∀ j, |posVS G Γ y cs j| ≤ (PbS n a E X : ℤ) := fun j => by
      unfold posVS posS PbS WS
      exact abs_copG_le hG (WB.small y hin hW _) (WB.small y hin hW _)
    have hk := bisectLen_le (b := chooseBS (posVS G Γ y cs)) hmn hok.1 hok.2.2
      (fun j => ⟨chooseBS_pos (posVS G Γ y cs) j, chooseBS_le (posVS G Γ y cs) j⟩) hp X
      (firstD (posVS G Γ y cs) (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs)) ⟨0, hm⟩)
    have h6 := fun W kk cvS fuel => cost_fastCore_le G O S y hO hG hin hW hcs W kk
      (chooseBS (posVS G Γ y cs)) (posVS G Γ y cs) (nullV (compRS G Γ cs)) cvS fuel _ hk
    have h7 := cCoreS_mono hmn (kBS n X (PbS n a E X)) Co
    calc _ ≤ cFastS n + 4 * n * n * n + ((flagCS G O S y Γ).cost +
          cCoreS n cs.length (kBS n X (PbS n a E X)) Co) :=
          Nat.add_le_add_left (Nat.add_le_add_left (h6 _ _ _ _) _) _
      _ ≤ _ := by omega
  · simp only [Costed.cost_pure]; omega

lemma cost_compRunBS_le {bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hW : WB y Γin E X Γ bud)
    (hcs : ∀ a, cs.get a ≠ y) (hmn : cs.length ≤ n) :
    (compRunBS G O S y X bud cs Γ).cost ≤ cCompS n a E X Co := by
  have hPy : ∀ σ ∈ cs.toFinset, σ ≠ y := fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a
  have h1 := cost_simPBS_le G O S y hO hG hin cs.toFinset hPy ((cs.length + 1) ^ 8 + 1) bud Γ hW
  have h1' : ((cs.length + 1) ^ 8 + 1) * (cTpS n Co + 4 * n * n * n + 4) ≤
      ((n + 1) ^ 8 + 1) * (cTpS n Co + 4 * n * n * n + 4) :=
    Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left (Nat.add_le_add_right hmn 1) 8; omega)
  obtain ⟨hW1, -⟩ := simPBS_WB G O S y hin cs.toFinset hPy ((cs.length + 1) ^ 8 + 1) bud Γ hW
  unfold compRunBS cCompS
  simp only [Costed.cost_bind]
  split_ifs
  · simp only [Costed.cost_pure]; omega
  · simp only [Costed.cost_bind]
    have h2 := cost_fastBS_le G O S y hO hG hin hW1 hcs hmn
    have h3 : ∀ o : Option ((Fin n → Vec n) × ℕ), (match o with
        | none => (pure ((simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.1,
            (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.2.2) : Costed _)
        | some (Γ', used) => pure (Γ', (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.2.2 - used)
          : Costed ((Fin n → Vec n) × ℕ)).cost = 0 := by
      intro o; rcases o with _ | ⟨_, _⟩ <;> rfl
    rcases (fastBS G O S y X (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.2.2 cs
      (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.1).val with _ | ⟨_, _⟩ <;>
      simp only [Costed.cost_pure] <;> omega

lemma cost_phase1BS_le {P : Finset (Fin n)} (hyP : y ∉ P) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n), WB y Γin E X Γ bud →
      (phase1BS G O S y X P l bud Γ).cost ≤ l.length * (4 * n ^ 5 + n * n + cCompS n a E X Co) := by
  intro l
  induction l with
  | nil => intros; simp [phase1BS]
  | cons i l ih =>
    intro bud Γ hW
    simp only [phase1BS, Costed.cost_bind, cost_tick, List.length_cons]
    have hcsP := compOfS_sub (G := G) Γ P i
    have hcs : ∀ a, (compOfS G Γ P i).get a ≠ y := fun a h => hyP (h ▸ hcsP a)
    have hmn : (compOfS G Γ P i).length ≤ n := by
      have := (compOfS_nodup (G := G) Γ P i).length_le_card; simpa using this
    have h1 := cost_compRunBS_le G O S y hO hG hin (X := X) (bud := bud) hW hcs hmn
    obtain ⟨hW1, -⟩ := compRunBS_WB G O S y hin (X' := X) (bud := bud) hW hcs
    have h2 := ih _ _ hW1
    rw [add_mul, one_mul]
    omega

/-- **The cost of the fueled symmetrizable affine macro**: on every input whose vectors have entries `≤ E`, with
pairing entries `≤ a` and oracle calls on vectors with entries `≤ VwS n a (E (2^X+1))` costing `≤ Co`, the macro
takes at most `CFS n a E X Co` steps. -/
theorem cost_affMacroFS_le (P : Finset (Fin n)) :
    (affMacroFS G O S y X Γin P).cost ≤ CFS n a E X Co := by
  unfold affMacroFS CFS
  split_ifs with hyP
  · simp
  · have h := cost_phase1BS_le G O S y hO hG hin hyP (nodesOf P) (2 ^ X) Γin (WB.init y hin)
    have hl : (nodesOf P).length ≤ n := by
      unfold nodesOf; exact (List.length_filter_le _ _).trans (by simp)
    exact h.trans (Nat.mul_le_mul_right _ hl)

end Cost

end SkewUG

end QuiverMutation
