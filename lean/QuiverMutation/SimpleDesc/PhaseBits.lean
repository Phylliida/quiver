import QuiverMutation.SimpleDesc.PhaseBitsBudget

/-!
# PHASE bit sizes: headline (`PHASE-PROOF.md` §11 "Bits"; §0.3 item 4, bit part)

For `U` with unit diagonal, `|U i j| ≤ s` and `|h₀ j| < 2^Z`, at the standard fuels `phaseFuel n Z` (the outer fuel
`outerFuel n Z` only bounds `τ`, see `ReachPh.tau_le`), **every integer and every numerator and denominator of a
rational** met by a run of `descendPh` has absolute value at most `bitV s n Z = 2^(2000·(size s + n²Z²))`, i.e.
`O(log s + n²Z²)` bits. The statement is split along the structure of the rule:

* `phaseBits_outer`: reachable outer states (`ReachPh`, iteration index `τ ≤ 22n(n+1)Z + n`): heights in
  `[1, 2^Z)`, entries of `E` and of `A = E + Eᵀ`; for a frame write `M`: entries of `M`, `Mᵀ E`, `Mᵀ E M`;
* `phaseBits_pdiv`: the close-pair scalars `h_y − h_x`, `j = ⌊h_x/(h_y − h_x)⌋`, `j(h_y − h_x)`, `h_x − j(h_y − h_x)`;
* `phaseBits_callEnd`: the total `W` returned by a call (the written column is `ε(e_y − W)`);
* `phaseBits_state`: every state `W` of a call at which an elementary action starts (`TP c W₀ A W`, see
  `elemT_tp`; a phase starts at `TP c W ∅ W`): entries of `W`, pairings, signed height, and for every firing (sweep,
  PD sort, enlargement; also a final failing one) the amount, the new total, its pairings and the tested height;
* `phaseBits_grow`: the values `(G b)_l` tested by the growth loop (growth vectors stay in `[0, 6]`:
  `GI.range`, `grow_step_range`, `update_range`);
* `phaseBits_fold`: a rounded fold (`L > 0`): the level, `det G_FF`, `w = G_FF⁻¹p_F` (value, numerator,
  denominator), `w/L` and `w/L + 1/2` (numerators, denominators), the rounding `f`, the sums `pᵀf`, `fᵀGf`,
  `fᵀGf/2`, `L·(fᵀGf/2)`, the coefficient `cc`, `t⁰`, `W + t⁰` and its pairings, every state of the corrections
  (`CorrReach`, at most the fuel `96n² + 1` of them): entries, pairings, signed height; and the result of the
  corrections loop;
* `phaseBits_fallback`: the affine fallback (`L ≤ 0`): `g`, `h(Y) − 2h_i`, `k`, `β`, `a`, `W + aβ`, its pairings
  and tested height.

Every operand of every arithmetic operation of the rule is one of the values above (or an entry of `E + Eᵀ`, a
height, a mark `≤ 6`), so products of two operands are `≤ bitV²` and the partial sums of the `≤ n`-term sums are
`≤ n·bitV²`; the constants of the height check (`32v`, `31H`, `2(−v)`) stay below `bitV` (all exponents used are
`≤ 1880·(size s + n²Z²)`). The constant 2000 is far from optimal; the exponents of the individual steps are explicit in the parametric
lemmas (`CtxK.tp`, `CtxK.fire_tp`, `CtxK.fallback`, `AffSit.fold_w`, `AffSit.fold_t`, `AffSit.fold_corr`,
`ReachPh.bounds`). Not covered: the internal rationals of the Gaussian elimination `gsolve` (only its output `w`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma pow_Z1_le {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) : (2 : ℤ) ^ (Z + 1) ≤ lam s n Z ^ 2 := by
  have := lam_two (s := s) hn hZ
  rw [pow_succ, sq]
  exact mul_le_mul (twoZ_le_lam hn) this (by norm_num) (by linarith)

lemma ctxKval_eq (s n Z : ℕ) :
    ctxKval s n Z = 2 ^ (Z + 1) * ((s : ℤ) * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))) := by
  unfold ctxKval; ring

lemma ctxKval_nonneg (s n Z : ℕ) : 0 ≤ ctxKval s n Z := by unfold ctxKval; positivity

/-! ### Arithmetic of the budget (generic in the unit `Lm ≥ 2`) -/

section Bud

variable {Lm K : ℤ} (hL2 : 2 ≤ Lm)
include hL2

lemma cst_le (k : ℕ) {q : ℤ} (hq : q ≤ 2 ^ k) : q ≤ Lm ^ k := le_trans hq (pow_le_pow_left₀ (by norm_num) hL2 k)

lemma bud_solve (hnL : (n : ℤ) ≤ Lm) (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) (hdetB : detB n ≤ Lm ^ 5)
    (hdn : dn n ≤ Lm ^ 6) {X : ℤ} (hX0 : 0 ≤ X) (hX : X ≤ 6 * n * K ^ 2) :
    6 * (n : ℤ) * K ^ 2 ≤ Lm ^ 370 ∧ dn n * K ^ 2 ≤ Lm ^ 372 ∧ detB n * X ≤ Lm ^ 375 ∧
      2 * detB n * X ≤ Lm ^ 376 ∧ 2 * (dn n * K ^ 2) + detB n * X ≤ Lm ^ 376 := by
  have h6 : (6 : ℤ) ≤ Lm ^ 3 := cst_le hL2 3 (by norm_num)
  have hdetB0 : 0 ≤ detB n := (detB_pos n).le
  have hdn0 : 0 ≤ dn n := dn_nonneg n
  have hLm0 : 0 ≤ Lm := by linarith
  have b1 : 6 * (n : ℤ) * K ^ 2 ≤ Lm ^ 370 := by
    calc 6 * (n : ℤ) * K ^ 2 ≤ Lm ^ 3 * Lm * (Lm ^ 183) ^ 2 := by gcongr
      _ = Lm ^ 370 := by ring
  have hXl : X ≤ Lm ^ 370 := le_trans hX b1
  have b2 : dn n * K ^ 2 ≤ Lm ^ 372 := by
    calc dn n * K ^ 2 ≤ Lm ^ 6 * (Lm ^ 183) ^ 2 := by gcongr
      _ = Lm ^ 372 := by ring
  have b3 : detB n * X ≤ Lm ^ 375 := by
    calc detB n * X ≤ Lm ^ 5 * Lm ^ 370 := by gcongr
      _ = Lm ^ 375 := by ring
  have b4 : 2 * detB n * X ≤ Lm ^ 376 := by
    calc 2 * detB n * X ≤ Lm * Lm ^ 5 * Lm ^ 370 := by gcongr
      _ = Lm ^ 376 := by ring
  have p1 : (0 : ℤ) ≤ Lm ^ 372 := pow_nonneg hLm0 _
  have b5 : 2 * (dn n * K ^ 2) ≤ Lm ^ 375 := by
    calc 2 * (dn n * K ^ 2) ≤ Lm ^ 3 * Lm ^ 372 := by
          have : (2 : ℤ) ≤ Lm ^ 3 := cst_le hL2 3 (by norm_num)
          gcongr
      _ = Lm ^ 375 := by ring
  have p2 : (0 : ℤ) ≤ Lm ^ 375 := pow_nonneg hLm0 _
  refine ⟨b1, b2, b3, b4, ?_⟩
  calc 2 * (dn n * K ^ 2) + detB n * X ≤ Lm ^ 375 + Lm ^ 375 := by linarith
    _ = 2 * Lm ^ 375 := by ring
    _ ≤ Lm * Lm ^ 375 := by gcongr
    _ = Lm ^ 376 := by ring

lemma bud_t (hnL : (n : ℤ) ≤ Lm) (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) (hfB : fB n K ≤ Lm ^ 373) :
    (n : ℤ) * K ^ 2 * fB n K ≤ Lm ^ 740 ∧ 12 * (n : ℤ) ^ 2 * fB n K ^ 2 ≤ Lm ^ 752 ∧
      73 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1122 ∧
      444 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1124 ∧
      445 * (n : ℤ) ^ 4 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1125 := by
  have hfB0 : 0 ≤ fB n K := by linarith [fB_one n K]
  have h12 : (12 : ℤ) ≤ Lm ^ 4 := cst_le hL2 4 (by norm_num)
  have h73 : (73 : ℤ) ≤ Lm ^ 7 := cst_le hL2 7 (by norm_num)
  have h445 : (445 : ℤ) ≤ Lm ^ 9 := cst_le hL2 9 (by norm_num)
  have b1 : (n : ℤ) * K ^ 2 * fB n K ≤ Lm ^ 740 := by
    calc (n : ℤ) * K ^ 2 * fB n K ≤ Lm * (Lm ^ 183) ^ 2 * Lm ^ 373 := by gcongr
      _ = Lm ^ 740 := by ring
  have b2 : 12 * (n : ℤ) ^ 2 * fB n K ^ 2 ≤ Lm ^ 752 := by
    calc 12 * (n : ℤ) ^ 2 * fB n K ^ 2 ≤ Lm ^ 4 * Lm ^ 2 * (Lm ^ 373) ^ 2 := by gcongr
      _ = Lm ^ 752 := by ring
  have hY : (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1115 := by
    calc (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 3 * (Lm ^ 183) ^ 2 * (Lm ^ 373) ^ 2 := by gcongr
      _ = Lm ^ 1115 := by ring
  have hY0 : (0 : ℤ) ≤ (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 := by positivity
  have b3 : 73 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1122 := by
    calc 73 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 = 73 * ((n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2) := by ring
      _ ≤ Lm ^ 7 * Lm ^ 1115 := by gcongr
      _ = Lm ^ 1122 := by ring
  have b4 : 444 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1124 := by
    calc 444 * (n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2 = 444 * ((n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2) := by ring
      _ ≤ Lm ^ 9 * Lm ^ 1115 := by gcongr; exact cst_le hL2 9 (by norm_num)
      _ = Lm ^ 1124 := by ring
  have b5 : 445 * (n : ℤ) ^ 4 * K ^ 2 * fB n K ^ 2 ≤ Lm ^ 1125 := by
    calc 445 * (n : ℤ) ^ 4 * K ^ 2 * fB n K ^ 2 = 445 * (n : ℤ) * ((n : ℤ) ^ 3 * K ^ 2 * fB n K ^ 2) := by ring
      _ ≤ Lm ^ 9 * Lm * Lm ^ 1115 := by gcongr
      _ = Lm ^ 1125 := by ring
  exact ⟨b1, b2, b3, b4, b5⟩

lemma bud_corr (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) {M T : ℤ} (hM0 : 0 ≤ M) (hM : M ≤ Lm ^ 1308)
    (hT0 : 0 ≤ T) (hT : T ≤ Lm ^ 388) :
    2 * T * M ≤ Lm ^ 1697 ∧ 2 * K * T * M ≤ Lm ^ 1880 := by
  constructor
  · calc 2 * T * M ≤ Lm * Lm ^ 388 * Lm ^ 1308 := by gcongr
      _ = Lm ^ 1697 := by ring
  · calc 2 * K * T * M ≤ Lm * Lm ^ 183 * Lm ^ 388 * Lm ^ 1308 := by gcongr
      _ = Lm ^ 1880 := by ring

lemma bud_fallback (hnL : (n : ℤ) ≤ Lm) (hK0 : 0 ≤ K) (hKl : K ≤ Lm ^ 183) :
    6 * (n : ℤ) * K ≤ Lm ^ 187 ∧ 3 * K ≤ Lm ^ 185 ∧ 19 * (n : ℤ) * K ≤ Lm ^ 189 ∧
      19 * (n : ℤ) * K ^ 3 ≤ Lm ^ 555 ∧ 362 * (n : ℤ) ^ 2 * K ^ 4 ≤ Lm ^ 743 ∧
      362 * (n : ℤ) ^ 2 * K ^ 5 ≤ Lm ^ 926 := by
  have h3 : (3 : ℤ) ≤ Lm ^ 2 := cst_le hL2 2 (by norm_num)
  have h6 : (6 : ℤ) ≤ Lm ^ 3 := cst_le hL2 3 (by norm_num)
  have h19 : (19 : ℤ) ≤ Lm ^ 5 := cst_le hL2 5 (by norm_num)
  have h362 : (362 : ℤ) ≤ Lm ^ 9 := cst_le hL2 9 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 6 * (n : ℤ) * K ≤ Lm ^ 3 * Lm * Lm ^ 183 := by gcongr
      _ = Lm ^ 187 := by ring
  · calc 3 * K ≤ Lm ^ 2 * Lm ^ 183 := by gcongr
      _ = Lm ^ 185 := by ring
  · calc 19 * (n : ℤ) * K ≤ Lm ^ 5 * Lm * Lm ^ 183 := by gcongr
      _ = Lm ^ 189 := by ring
  · calc 19 * (n : ℤ) * K ^ 3 ≤ Lm ^ 5 * Lm * (Lm ^ 183) ^ 3 := by gcongr
      _ = Lm ^ 555 := by ring
  · calc 362 * (n : ℤ) ^ 2 * K ^ 4 ≤ Lm ^ 9 * Lm ^ 2 * (Lm ^ 183) ^ 4 := by gcongr
      _ = Lm ^ 743 := by ring
  · calc 362 * (n : ℤ) ^ 2 * K ^ 5 ≤ Lm ^ 9 * Lm ^ 2 * (Lm ^ 183) ^ 5 := by gcongr
      _ = Lm ^ 926 := by ring

end Bud

section Headline

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z)
include hU hs hZ

lemma reach_pos {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) (a : Fin n) :
    1 ≤ n ∧ 1 ≤ Z := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt, ?_⟩
  have := (hR.bounds hU (phaseFuel_ok n Z) hZ hs).2.1 a
  rcases Nat.eq_zero_or_pos Z with h0 | h0
  · subst h0; simp at this; omega
  · exact h0

/-- The facts used for every call context of a reachable state. -/
lemma reach_ctx {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) {x y : Fin n}
    (hc : choosePair E h = some (x, y)) :
    CtxK ⟨E, h, y⟩ (ctxKval s n Z) ∧ 1 ≤ n ∧ 1 ≤ Z ∧ 0 ≤ ctxKval s n Z ∧
      ctxKval s n Z ≤ lam s n Z ^ 183 ∧ 2 ≤ lam s n Z ∧ (n : ℤ) ≤ lam s n Z := by
  obtain ⟨hn, hZ1⟩ := reach_pos hU hs hZ hR y
  exact ⟨hR.ctxK hU (phaseFuel_ok n Z) hZ hs hc, hn, hZ1, ctxKval_nonneg s n Z, ctxKval_le hn hZ1,
    lam_two hn hZ1, n_le_lam hZ1⟩

/-- **Bits of the outer loop.** At every reachable state (iteration index `τ ≤ 22n(n+1)Z + n`): heights in
`[1, 2^Z)`, entries of `E` and `E + Eᵀ`, and for the next frame write `M` the entries of `M`, `Mᵀ E` and
`Mᵀ E M`, all `≤ 2^(2000(size s + n²Z²))`. -/
theorem phaseBits_outer {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) :
    τ ≤ 22 * n * (n + 1) * Z + n ∧ (∀ j, 0 < h j ∧ h j < 2 ^ Z) ∧
    (∀ a b, |E a b| ≤ bitV s n Z ∧ |symA E a b| ≤ bitV s n Z) ∧
    ∀ M, stepPh (phaseFuel n Z) E h = .next M → ∀ a b,
      |M a b| ≤ bitV s n Z ∧ |(Mᵀ * E) a b| ≤ bitV s n Z ∧ |(Mᵀ * E * M) a b| ≤ bitV s n Z := by
  have hF := phaseFuel_ok n Z
  obtain ⟨⟨Mt, hFi⟩, hh, -, -⟩ := hR.bounds hU hF hZ hs
  have hE := hR.E_le hU hF hZ hs
  set B : ℤ := (s : ℤ) * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) with hB
  have hKB : ctxKval s n Z = 2 ^ (Z + 1) * B := ctxKval_eq s n Z
  refine ⟨hR.tau_le hU hF hZ, hh, fun a b => ?_, fun M hM a b => ?_⟩
  · obtain ⟨hn, hZ1⟩ := reach_pos hU hs hZ hR a
    have hKl := ctxKval_le (s := s) hn hZ1
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hE a b)
    have h2B : 2 * B ≤ ctxKval s n Z := by
      rw [hKB, pow_succ]
      have : (1 : ℤ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
      nlinarith
    have h1 : |E a b| ≤ lam s n Z ^ 183 := by linarith [hE a b]
    have h2 : |symA E a b| ≤ lam s n Z ^ 183 := by
      simp only [symA, Matrix.add_apply, transpose_apply]
      have := abs_add_le (E a b) (E b a)
      linarith [hE a b, hE b a]
    exact ⟨le_bitV hn hZ1 (by norm_num) h1, le_bitV hn hZ1 (by norm_num) h2⟩
  · obtain ⟨hn, hZ1⟩ := reach_pos hU hs hZ hR a
    have hKl := ctxKval_le (s := s) hn hZ1
    have h2Z := pow_Z1_le (s := s) hn hZ1
    have hL := lam_two (s := s) hn hZ1
    obtain ⟨hM1, hM2, hM3, -⟩ := stepPh_bounds hU hF hFi (fun j => (hh j).2) (B := B) hE hM
    have hK0 := ctxKval_nonneg s n Z
    refine ⟨le_bitV hn hZ1 (k := 2) (by norm_num) (le_trans (hM1 a b) h2Z),
      le_bitV hn hZ1 (k := 183) (by norm_num) (by rw [← hKB] at hM2; exact le_trans (hM2 a b) hKl), ?_⟩
    have e4 : (4 : ℤ) ^ (Z + 1) = 2 ^ (Z + 1) * 2 ^ (Z + 1) := by rw [← mul_pow]; norm_num
    have e : (4 : ℤ) ^ (Z + 1) * B = 2 ^ (Z + 1) * ctxKval s n Z := by
      rw [hKB, e4]; ring
    have h3 : |(Mᵀ * E * M) a b| ≤ lam s n Z ^ 2 * lam s n Z ^ 183 := by
      calc |(Mᵀ * E * M) a b| ≤ 4 ^ (Z + 1) * B := hM3 a b
        _ = 2 ^ (Z + 1) * ctxKval s n Z := e
        _ ≤ lam s n Z ^ 2 * lam s n Z ^ 183 := by gcongr
    exact le_bitV hn hZ1 (k := 185) (by norm_num) (by rw [← pow_add] at h3; exact h3)

/-- **Bits of the close-pair arithmetic**: for two labels `x, y` of a reachable state, `h_y − h_x`, the pair-division
quotient `j = ⌊h_x/(h_y − h_x)⌋`, `j·(h_y − h_x)` and `h_x − j·(h_y − h_x)` (all `< 2^(Z+1)` in absolute value). -/
theorem phaseBits_pdiv {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h) (x y : Fin n) :
    |h y - h x| ≤ bitV s n Z ∧ |h x / (h y - h x)| ≤ bitV s n Z ∧
      |h x / (h y - h x) * (h y - h x)| ≤ bitV s n Z ∧ |h x - h x / (h y - h x) * (h y - h x)| ≤ bitV s n Z := by
  obtain ⟨-, hh, -, -⟩ := hR.bounds hU (phaseFuel_ok n Z) hZ hs
  obtain ⟨hn, hZ1⟩ := reach_pos hU hs hZ hR x
  have h2Z := pow_Z1_le (s := s) hn hZ1
  have hP : (2 : ℤ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  have hx := hh x
  have hy := hh y
  set t := h y - h x with ht
  have hV : ∀ v : ℤ, v ≤ 2 ^ (Z + 1) → v ≤ bitV s n Z := fun v hv =>
    le_bitV hn hZ1 (k := 2) (by norm_num) (le_trans hv h2Z)
  have ht1 : |t| < 2 ^ Z := by rw [abs_lt]; constructor <;> linarith
  have hq : |h x / t| ≤ |h x| := Int.abs_ediv_le_abs _ _
  have hhx : |h x| < 2 ^ Z := by rw [abs_of_pos hx.1]; exact hx.2
  -- `h x = t * (h x / t) + h x % t` with `0 ≤ h x % t < |t|` (or `t = 0`)
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0]; simp only [Int.ediv_zero, zero_mul, sub_zero, abs_zero]
    refine ⟨hV _ (by positivity), hV _ (by positivity), hV _ (by positivity), hV _ (by linarith)⟩
  have hr : |h x - h x / t * t| ≤ |t| := by
    have e := Int.ediv_add_emod (h x) t
    have h1 := Int.emod_nonneg (h x) h0
    have h2 := Int.emod_lt (h x) h0
    rw [Int.natCast_natAbs] at h2
    have e2 : h x - h x / t * t = h x % t := by linarith
    rw [e2, abs_of_nonneg h1]; exact h2.le
  have hprod : |h x / t * t| ≤ |h x| + |t| := by
    have : h x / t * t = h x - (h x - h x / t * t) := by ring
    rw [this]
    exact le_trans (abs_sub _ _) (by linarith)
  refine ⟨hV _ (by linarith), hV _ (by linarith), hV _ (by linarith), hV _ (by linarith)⟩

/-- **Bits of a finished call**: the total `W` returned by `callLoop` (the frame write is `ε(e_y − W)`). -/
theorem phaseBits_callEnd {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y))
    (hcall : ∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j) {W : Vec n} {ε : ℤ}
    (hcl : (⟨E, h, y⟩ : Ctx n).callLoop (phaseFuel n Z) (phaseFuel n Z).phases 0 = .ok W ε) :
    |ε| ≤ 1 ∧ ∀ l, |W l| ≤ bitV s n Z := by
  have hF := phaseFuel_ok n Z
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL, hnL⟩ := reach_ctx hU hs hZ hR hc
  obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU hF hZ hs
  have hE := elemT_tp hU (c := ⟨E, h, y⟩) hFi hc hF.corr
  have hq := callLoop_qc hK.ok hE hF.fuel _ 0 W ε (tp_start hK.ok hcall) hcl
  have h2 := hq.two_sum_le hK.ok
  have hH : (⟨E, h, y⟩ : Ctx n).H ≤ ctxKval s n Z := hK.h y
  refine ⟨hq.eps, fun l => ?_⟩
  have := abs_le_nrm W l
  have h3 : nrm W ≤ 3 * ctxKval s n Z := by unfold nrm; linarith
  have h4 : 3 * ctxKval s n Z ≤ lam s n Z ^ 185 := by
    have : (3 : ℤ) ≤ lam s n Z ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hL 2; norm_num at this; linarith
    calc 3 * ctxKval s n Z ≤ lam s n Z ^ 2 * lam s n Z ^ 183 := by gcongr
      _ = lam s n Z ^ 185 := by ring
  exact le_bitV hn hZ1 (k := 185) (by norm_num) (by linarith)

/-- **Bits of the states of a call and of every firing.** -/
theorem phaseBits_state {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y)) {W₀ W : Vec n} {A : Finset (Fin n)}
    (hP : TP ⟨E, h, y⟩ W₀ A W) :
    (∀ l, |W l| ≤ bitV s n Z) ∧ (∀ j, |(⟨E, h, y⟩ : Ctx n).p W j| ≤ bitV s n Z) ∧
      |(⟨E, h, y⟩ : Ctx n).ht W| ≤ bitV s n Z ∧
      ∀ i, (∀ l, |(⟨E, h, y⟩ : Ctx n).fire W i l| ≤ bitV s n Z) ∧
        (∀ j, |(⟨E, h, y⟩ : Ctx n).p ((⟨E, h, y⟩ : Ctx n).fire W i) j| ≤ bitV s n Z) ∧
        |(⟨E, h, y⟩ : Ctx n).ht ((⟨E, h, y⟩ : Ctx n).fire W i)| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL, hnL⟩ := reach_ctx hU hs hZ hR hc
  set c : Ctx n := ⟨E, h, y⟩
  obtain ⟨-, -, hn1, hp, hht0, hhtK⟩ := hK.tp hP
  have hKp : ∀ k : ℕ, ctxKval s n Z ^ k ≤ lam s n Z ^ (183 * k) := fun k => by
    rw [pow_mul]; exact pow_le_pow_left₀ hK0 hKl k
  have hV : ∀ k : ℕ, k ≤ 10 → ∀ v : ℤ, v ≤ ctxKval s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 (k := 183 * k) (by omega) (le_trans hv (hKp k))
  refine ⟨fun l => hV 1 (by norm_num) _ ?_, fun j => hV 2 (by norm_num) _ (hp j),
    hV 1 (by norm_num) _ (by rw [abs_of_pos hht0]; simpa using hhtK), fun i => ?_⟩
  · have := abs_le_nrm W l; have := nrm_nonneg W; simp; linarith
  obtain ⟨-, hf1, hf2, hf3⟩ := hK.fire_tp hP i
  refine ⟨fun l => hV 3 (by norm_num) _ ?_, fun j => hV 4 (by norm_num) _ (hf2 j), hV 4 (by norm_num) _ hf3⟩
  have := abs_le_nrm (c.fire W i) l; linarith

/-- **Bits of the growth loop**: for every growth vector with entries in `[0, 6]` the tested values `(G b)_l`. -/
theorem phaseBits_grow {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh (phaseFuel n Z) U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y)) {b : Vec n} (hb : Range6 b) (l : Fin n) :
    |gb (⟨E, h, y⟩ : Ctx n).G b l| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL, hnL⟩ := reach_ctx hU hs hZ hR hc
  have h1 := hK.gb_le hb l
  have h6 : (6 : ℤ) ≤ lam s n Z ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL 3; norm_num at this; linarith
  have h2 : 6 * (n : ℤ) * ctxKval s n Z ≤ lam s n Z ^ 3 * lam s n Z * lam s n Z ^ 183 := by gcongr
  exact le_bitV hn hZ1 (k := 187) (by norm_num) (by
    have e : lam s n Z ^ 3 * lam s n Z * lam s n Z ^ 183 = lam s n Z ^ 187 := by ring
    linarith)

/-- **Bits of a rounded fold** (`L > 0`) and of its corrections (`PHASE-PROOF.md` §4, §11): the level, `det G_FF`,
`w = G_FF⁻¹p_F` (value, numerator, denominator), `w/L` and `w/L + 1/2` (numerators and denominators), the rounding
`f`, the sums `pᵀf`, `fᵀGf`, `fᵀGf/2`, `L·(fᵀGf/2)`, the coefficient `cc`, the translation `t⁰` and `W + t⁰`, the
pairings of `W + t⁰` (`q⁰`), every state of the corrections (entries, pairings, signed height), and the result of
the corrections loop whose height is tested. -/
theorem phaseBits_fold {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : TP c W₀ A W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
    {J : Finset (Fin n)} (hJ : J = comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b)
    (hL : 0 < c.lev J d W) :
    |c.lev J d W| ≤ bitV s n Z ∧ |(c.foldN J d).det| ≤ bitV s n Z ∧
    (∀ a, |c.foldW J d W a| ≤ bitV s n Z ∧ ((c.foldW J d W a).den : ℤ) ≤ bitV s n Z ∧
      |(c.foldW J d W a).num| ≤ bitV s n Z ∧
      ((c.foldW J d W a / c.lev J d W).den : ℤ) ≤ bitV s n Z ∧
      |(c.foldW J d W a / c.lev J d W).num| ≤ bitV s n Z ∧
      ((c.foldW J d W a / c.lev J d W + 1 / 2).den : ℤ) ≤ bitV s n Z ∧
      |(c.foldW J d W a / c.lev J d W + 1 / 2).num| ≤ bitV s n Z) ∧
    (∀ l, |c.fvec J d W l| ≤ bitV s n Z) ∧
    |∑ l ∈ J, c.p W l * c.fvec J d W l| ≤ bitV s n Z ∧
    |∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m| ≤ bitV s n Z ∧
    |(∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2| ≤ bitV s n Z ∧
    |c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤ bitV s n Z ∧
    |(∑ l ∈ J, c.p W l * c.fvec J d W l) -
      c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤ bitV s n Z ∧
    (∀ l, |c.foldT J d W l| ≤ bitV s n Z ∧ |(W + c.foldT J d W) l| ≤ bitV s n Z) ∧
    (∀ m, |c.p (W + c.foldT J d W) m| ≤ bitV s n Z) ∧
    (∀ (i : ℕ) (W' : Vec n), i ≤ (phaseFuel n Z).corr → CorrReach c J (W + c.foldT J d W) i W' →
      (∀ l, |W' l| ≤ bitV s n Z) ∧ (∀ m, |c.p W' m| ≤ bitV s n Z) ∧ |c.ht W'| ≤ bitV s n Z) ∧
    (∀ W' : Vec n, c.corrLoop J (phaseFuel n Z).corr (W + c.foldT J d W) = some W' →
      (∀ l, |W' l| ≤ bitV s n Z) ∧ (∀ m, |c.p W' m| ≤ bitV s n Z) ∧ |c.ht W'| ≤ bitV s n Z) := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reach_ctx hU hs hZ hR hc
  have hAS : AffSit c (ctxKval s n Z) W J d := by subst hJ hd; exact AffSit.of hK hP hgi hj haff
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lam s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  have hlev := hAS.lev_le
  obtain ⟨-, hdet, hw⟩ := hAS.fold_w hL
  obtain ⟨bL, bW, bDL, b2DL, bnum⟩ := bud_solve hL2 hnL hK0 hKl (detB_le hZ1) (dn_le hn hZ1)
    (abs_nonneg (c.lev J d W)) hlev
  obtain ⟨hf, hS1, hS2, hS2h, hLS, hcc, hT, hWT, hq⟩ := hAS.fold_t hL
  have hfB := fB_le hn hZ1 hK0 hKl
  obtain ⟨bS1, bS2, bcc, bT, bWT⟩ := bud_t hL2 hnL hK0 hKl hfB
  have hmB := mB_le hn hZ1 hK0 hKl
  have hcorr : (phaseFuel n Z).corr = 96 * n ^ 2 + 1 := rfl
  have hcorrB : ∀ (i : ℕ) (W' : Vec n), i ≤ (phaseFuel n Z).corr → CorrReach c J (W + c.foldT J d W) i W' →
      (∀ l, |W' l| ≤ bitV s n Z) ∧ (∀ m, |c.p W' m| ≤ bitV s n Z) ∧ |c.ht W'| ≤ bitV s n Z := by
    intro i W' hi hRc
    obtain ⟨-, c1, c2, c3⟩ := hAS.fold_corr hL hRc
    have h13i : (13 : ℤ) ^ i ≤ lam s n Z ^ 388 :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by rw [hcorr] at hi; exact hi)) (c13_le hn hZ1)
    obtain ⟨b1, b2⟩ := bud_corr hL2 hK0 hKl (mB_nonneg n hK0) hmB (by positivity) h13i
    refine ⟨fun l => hV 1697 (by norm_num) _ ?_, fun m => hV 1880 (by norm_num) _ (le_trans (c2 m) b2),
      hV 1880 (by norm_num) _ (le_trans c3 b2)⟩
    have := abs_le_nrm W' l; linarith
  have hLS' : |c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤
      73 * (n : ℤ) ^ 3 * ctxKval s n Z ^ 2 * fB n (ctxKval s n Z) ^ 2 := by
    have : (0 : ℤ) ≤ (n : ℤ) ^ 3 * ctxKval s n Z ^ 2 * fB n (ctxKval s n Z) ^ 2 := by positivity
    linarith
  refine ⟨hV 370 (by norm_num) _ (le_trans hlev bL), hV 5 (by norm_num) _ (le_trans hdet (detB_le hZ1)),
    fun a => ?_, fun l => hV 373 (by norm_num) _ (le_trans (hf l) hfB), hV 740 (by norm_num) _ (le_trans hS1 bS1),
    hV 752 (by norm_num) _ (le_trans hS2 bS2), hV 752 (by norm_num) _ (le_trans hS2h bS2),
    hV 1122 (by norm_num) _ (le_trans hLS' bcc), hV 1122 (by norm_num) _ (le_trans hcc bcc),
    fun l => ⟨hV 1124 (by norm_num) _ (le_trans (hT l) bT), hV 1125 (by norm_num) _ ?_⟩,
    fun m => hV 1308 (by norm_num) _ (le_trans (hq m) hmB), hcorrB, fun W' hcl => ?_⟩
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hw a
    have bW' : ((dn n * ctxKval s n Z ^ 2 : ℤ) : ℚ) ≤ ((lam s n Z ^ 372 : ℤ) : ℚ) := by exact_mod_cast bW
    refine ⟨?_, hV 5 (by norm_num) _ (le_trans w2 (detB_le hZ1)), hV 372 (by norm_num) _ (le_trans w3 bW),
      hV 375 (by norm_num) _ (le_trans w4 bDL), hV 372 (by norm_num) _ (le_trans w5 bW),
      hV 376 (by norm_num) _ (le_trans w6 b2DL), hV 376 (by norm_num) _ (le_trans w7 bnum)⟩
    have hb : ((lam s n Z ^ 372 : ℤ) : ℚ) ≤ ((bitV s n Z : ℤ) : ℚ) := by
      exact_mod_cast hV 372 (by norm_num) _ le_rfl
    push_cast at bW' hb ⊢
    linarith
  · have := abs_le_nrm (W + c.foldT J d W) l; linarith
  · obtain ⟨i, hi, hRc⟩ := corrLoop_reach c J _ _ 0 _ W' CorrReach.zero hcl
    exact hcorrB i W' (by omega) hRc

/-- **Bits of the affine fallback** (`L ≤ 0`): `g = h(d)`, `h(Y) − 2h_i`, `k`, `β = e_i + k d`, `a = (Y, β)`, the new
total `W + aβ`, its pairings and its tested signed height (for marks `0 ≤ d ≤ 6`, e.g. `marks_range`). -/
theorem phaseBits_fallback {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W)
    {J : Finset (Fin n)} {d : Vec n} (hd : Range6 d) (i : Fin n) {g k a : ℤ} {β : Vec n}
    (hg : g = ∑ l ∈ J, d l * c.h l) (hk : k = (c.ht W - 2 * c.h i) / (2 * g)) (hβ : β = ev i + k • d)
    (ha : a = ∑ l, β l * c.p W l) :
    |g| ≤ bitV s n Z ∧ |c.ht W - 2 * c.h i| ≤ bitV s n Z ∧ |k| ≤ bitV s n Z ∧ (∀ l, |β l| ≤ bitV s n Z) ∧
      |a| ≤ bitV s n Z ∧ (∀ l, |(W + a • β) l| ≤ bitV s n Z) ∧ (∀ m, |c.p (W + a • β) m| ≤ bitV s n Z) ∧
      |c.ht (W + a • β)| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reach_ctx hU hs hZ hR hc
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lam s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hK.fallback hP hd i hg hk hβ ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bud_fallback hL2 hnL hK0 hKl
  refine ⟨hV 187 (by norm_num) _ (le_trans f1 b1), hV 185 (by norm_num) _ (le_trans f2 b2),
    hV 185 (by norm_num) _ (le_trans f3 b2), fun l => hV 189 (by norm_num) _ ?_,
    hV 555 (by norm_num) _ (le_trans f5 b4), fun l => hV 743 (by norm_num) _ ?_,
    fun m => hV 926 (by norm_num) _ (le_trans (f7 m) b6), hV 926 (by norm_num) _ (le_trans f8 b6)⟩
  · exact le_trans (abs_le_nrm β l) (le_trans f4 b3)
  · have := abs_le_nrm (W + a • β) l; have := nrm_nonneg (W + a • β); linarith

end Headline

end QuiverMutation.SimpleDesc.Phase
