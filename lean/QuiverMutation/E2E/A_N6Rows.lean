import QuiverMutation.E2E.A_N6Oracle
import QuiverMutation.E2E.A_RowsCost

/-!
# E2E (A10): the maximizing rows

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). Theorem X′ needs the rows `r₊`, `r₋` that maximize `|adj(ρI − Φ)_{r a}|`
and `|adj(ρ⁻¹I − Φ)_{r a}|`. At a seed all rows of these adjugates are proportional to one vector with no zero entry
(`Caps.adj_rows`, `Caps.ell_ne`), so it suffices to compare at the column `a₀ = 0`.

* `cmpRow`: `|P_b(ρ)| < |P_r(ρ)|` by two exact sign queries at `t = ρ` (`SelC.sgnC`): the signs of `P_r − P_b` and
  `P_r + P_b` agree and are nonzero (`lt_abs_iff_sign`);
* `argmaxC`: a scan keeping the current best (`argmaxC_spec`: the result maximizes `f` when the comparisons are exact);
* `rowsMaxC`: the scan over all rows for the entries of `adj(ρI − Φ)` (`Sel.adjEntry`) and of `ρ^{n−1} adj(ρ⁻¹I − Φ)`
  (`adjEntryM`, the balanced normalization) at column `0`;
* **`rowsMaxC_spec`**: at a seed the computed rows maximize the absolute values at column `0`; **`rows_max`**: with the
  frame data (`hroots`) they maximize every column, and their rows are nonzero;
* `cost_rowsMaxC_le`: `≤ cRowsMax n s = 2n(2n + 2 sigP n s)`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The comparison and the scan -/

/-- `sign(x − y) = sign(x + y) ≠ 0` iff `|y| < |x|`. -/
lemma lt_abs_iff_sign (x y : ℝ) :
    (SignType.sign (x - y) = SignType.sign (x + y) ∧ SignType.sign (x - y) ≠ 0) ↔ |y| < |x| := by
  rcases lt_trichotomy (x - y) 0 with h1 | h1 | h1 <;> rcases lt_trichotomy (x + y) 0 with h2 | h2 | h2 <;>
    simp only [sign_neg, sign_pos, sign_zero, h1, h2, ne_eq, reduceCtorEq, not_false_eq_true, and_true,
      and_false, not_true_eq_false] <;>
    first
    | (constructor
       · intro; rw [abs_lt]; constructor <;> cases abs_cases x <;> cases abs_cases y <;> linarith
       · intro; trivial)
    | (constructor
       · intro h; exact absurd h (by decide)
       · intro h; rw [abs_lt] at h; cases abs_cases x <;> linarith [h.1, h.2])

/-- **The comparison** `|P_b(ρ)| < |P_r(ρ)|` by two exact sign queries (`P_r − P_b` and `P_r + P_b`, `2n` steps to
build). -/
def cmpRow (B' : Mat n) (σ : Equiv.Perm (Fin n)) (fch : List ℤ) (E : Fin n → List ℤ) (r b : Fin n) : Costed Bool := do
  tick (2 * n)
  let s1 ← SelC.sgnC B' σ fch (LP.add (E r) (LP.scale (-1) (E b)))
  let s2 ← SelC.sgnC B' σ fch (LP.add (E r) (E b))
  pure (decide (s1 = s2 ∧ s1 ≠ 0))

/-- **The scan**: keep the current best, replace it when the comparison says so. -/
def argmaxC (cmp : Fin n → Fin n → Costed Bool) : Fin n → List (Fin n) → Costed (Fin n)
  | b, [] => pure b
  | b, r :: l => do
    let c ← cmp r b
    argmaxC cmp (if c then r else b) l

lemma argmaxC_spec (cmp : Fin n → Fin n → Costed Bool) (f : Fin n → ℝ)
    (hcmp : ∀ r b, (cmp r b).val = decide (f b < f r)) :
    ∀ (l : List (Fin n)) (b : Fin n), f b ≤ f (argmaxC cmp b l).val ∧ ∀ r ∈ l, f r ≤ f (argmaxC cmp b l).val := by
  intro l
  induction l with
  | nil => intro b; simp [argmaxC]
  | cons r l ih =>
    intro b
    simp only [argmaxC, val_bind, hcmp]
    by_cases h : f b < f r
    · simp only [h, decide_true, if_true]
      obtain ⟨h1, h2⟩ := ih r
      refine ⟨le_trans h.le h1, fun r' hr' => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact h1
      · exact h2 r' hr'
    · simp only [h, decide_false]
      obtain ⟨h1, h2⟩ := ih b
      refine ⟨h1, fun r' hr' => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact le_trans (not_lt.1 h) h1
      · exact h2 r' hr'

lemma cost_argmaxC_le (cmp : Fin n → Fin n → Costed Bool) {c : ℕ} (hc : ∀ r b, (cmp r b).cost ≤ c) :
    ∀ (l : List (Fin n)) (b : Fin n), (argmaxC cmp b l).cost ≤ l.length * c := by
  intro l
  induction l with
  | nil => intro b; simp [argmaxC]
  | cons r l ih =>
    intro b
    simp only [argmaxC, cost_bind, List.length_cons]
    have h1 := hc r b
    have h2 := ih (if (cmp r b).val then r else b)
    rw [Nat.succ_mul]; omega

/-- **The maximizing rows** (column `0`): the scans over the entries of `adj(ρI − Φ)` and of `ρ^{n−1} adj(ρ⁻¹I − Φ)`. -/
def rowsMaxC (B' : Mat n) (σ : Equiv.Perm (Fin n)) (fch : List ℤ) (Bs : List (Mat n)) :
    Costed (Option (Fin n × Fin n)) :=
  if h : 0 < n then do
    let rp ← argmaxC (cmpRow B' σ fch (fun r => Sel.adjEntry Bs r ⟨0, h⟩)) ⟨0, h⟩ (List.finRange n)
    let rm ← argmaxC (cmpRow B' σ fch (fun r => adjEntryM Bs r ⟨0, h⟩)) ⟨0, h⟩ (List.finRange n)
    pure (some (rp, rm))
  else pure none

/-! ### Exactness at a seed -/

lemma eval_sub_poly (μ : ℝ) (l m : List ℤ) : LP.eval μ (LP.add l (LP.scale (-1) m)) = LP.eval μ l - LP.eval μ m := by
  rw [Exact.eval_add, LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_scale, map_mul, Polynomial.aeval_C]
  simp; ring

lemma eval_add_poly (μ : ℝ) (l m : List ℤ) : LP.eval μ (LP.add l m) = LP.eval μ l + LP.eval μ m :=
  Exact.eval_add μ l m

/-- At a seed, `cmpRow` compares the absolute values of the polynomials at `ρ`. -/
lemma cmpRow_val {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 : Mat n} (sd : SpectralData B0) {L : Mat n}
    (hgram : Lᵀ * companion B0 * L = companionAt B' σ) (hU : IsUnitri (companionAt B' σ))
    (hcox : coxeter B0 * L = L * reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) (E : Fin n → List ℤ)
    (r b : Fin n) :
    (cmpRow B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) E r b).val =
      decide (|LP.eval sd.ρ (E b)| < |LP.eval sd.ρ (E r)|) := by
  have hsgn := Sel.sgnAt_spec sd hgram hU hcox
  simp only [cmpRow, val_bind, val_pure]
  have h1 : (SelC.sgnC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LP.add (E r) (LP.scale (-1) (E b)))).val = SignType.sign (LP.eval sd.ρ (E r) - LP.eval sd.ρ (E b)) := by
    show Sel.sgnAt _ _ = _
    rw [hsgn, eval_sub_poly]
  have h2 : (SelC.sgnC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LP.add (E r) (E b))).val = SignType.sign (LP.eval sd.ρ (E r) + LP.eval sd.ρ (E b)) := by
    show Sel.sgnAt _ _ = _
    rw [hsgn, eval_add_poly]
  rw [h1, h2]
  exact decide_eq_decide.2 (lt_abs_iff_sign _ _)

/-- **The computed rows maximize the absolute values at column `0`** (at a seed of `U = companionAt B' σ`). -/
theorem rowsMaxC_spec {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 : Mat n} (sd : SpectralData B0) {L : Mat n}
    (hgram : Lᵀ * companion B0 * L = companionAt B' σ) (hU : IsUnitri (companionAt B' σ))
    (hcox : coxeter B0 * L = L * reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) (hn : 0 < n) :
    ∃ rp rm : Fin n,
      (rowsMaxC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val = some (rp, rm) ∧
      (∀ r, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          r ⟨0, hn⟩| ≤
        |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          rp ⟨0, hn⟩|) ∧
      (∀ r, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          r ⟨0, hn⟩| ≤
        |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          rm ⟨0, hn⟩|) := by
  set Φ := reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple with hΦ
  have hρ0 : 0 < sd.ρ := by have := sd.one_lt; linarith
  set fP : Fin n → ℝ := fun r => |LP.eval sd.ρ (Sel.adjEntry (LinAlg.adjC n Φ).val r ⟨0, hn⟩)| with hfP
  set fM : Fin n → ℝ := fun r => |LP.eval sd.ρ (adjEntryM (LinAlg.adjC n Φ).val r ⟨0, hn⟩)| with hfM
  have hP := argmaxC_spec (cmpRow B' σ (LinAlg.berk n Φ) (fun r => Sel.adjEntry (LinAlg.adjC n Φ).val r ⟨0, hn⟩)) fP
    (fun r b => cmpRow_val sd hgram hU hcox (fun r => Sel.adjEntry (LinAlg.adjC n Φ).val r ⟨0, hn⟩) r b)
    (List.finRange n) ⟨0, hn⟩
  have hM := argmaxC_spec (cmpRow B' σ (LinAlg.berk n Φ) (fun r => adjEntryM (LinAlg.adjC n Φ).val r ⟨0, hn⟩)) fM
    (fun r b => cmpRow_val sd hgram hU hcox (fun r => adjEntryM (LinAlg.adjC n Φ).val r ⟨0, hn⟩) r b)
    (List.finRange n) ⟨0, hn⟩
  set rp := (argmaxC (cmpRow B' σ (LinAlg.berk n Φ) (fun r => Sel.adjEntry (LinAlg.adjC n Φ).val r ⟨0, hn⟩))
    ⟨0, hn⟩ (List.finRange n)).val with hrp
  set rm := (argmaxC (cmpRow B' σ (LinAlg.berk n Φ) (fun r => adjEntryM (LinAlg.adjC n Φ).val r ⟨0, hn⟩))
    ⟨0, hn⟩ (List.finRange n)).val with hrm
  refine ⟨rp, rm, ?_, fun r => ?_, fun r => ?_⟩
  · simp only [rowsMaxC, dif_pos hn, val_bind, val_pure, hrp, hrm]
  · have := hP.2 r (List.mem_finRange r)
    simp only [hfP, Sel.eval_adjEntry] at this
    exact this
  · have := hM.2 r (List.mem_finRange r)
    simp only [hfM, eval_adjEntryM Φ hρ0.ne', abs_mul, abs_pow, abs_of_pos hρ0] at this
    exact le_of_mul_le_mul_left this (pow_pos hρ0 _)

/-- **The maximizing rows at a seed**: the computed rows maximize the absolute values in every column, and their rows
are nonzero (the hypotheses of Theorem X′). -/
theorem rows_max {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {L : Mat n}
    (hgram : Lᵀ * companion B0 * L = companionAt B' σ) (hU : IsUnitri (companionAt B' σ))
    (hcox : coxeter B0 * L = L * reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a)) (hn : 0 < n) :
    ∃ rp rm : Fin n,
      (rowsMaxC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val = some (rp, rm) ∧
      (∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          r a| ≤
        |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)) rp a|) ∧
      (∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          r a| ≤
        |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          rm a|) ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          rp a ≠ 0) ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
          rm a ≠ 0) := by
  set Φ := reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple with hΦ
  obtain ⟨rp, rm, hrows, hP0, hM0⟩ := rowsMaxC_spec sd hgram hU hcox hn
  set a0 : Fin n := ⟨0, hn⟩
  have hrow := fun r => Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox r
  have hne := fun a => Caps.ell_ne hskew hup hconn hwild sd hroots a
  -- maximality in every column
  have hmaxP : ∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal Φ) r a| ≤ |adjugate (scalar (Fin n) sd.ρ - toReal Φ) rp a| := by
    intro r a
    obtain ⟨⟨ar, har⟩, -⟩ := hrow r
    obtain ⟨⟨ap, hap⟩, -⟩ := hrow rp
    have h0 := hP0 r
    rw [har, hap, abs_mul, abs_mul] at h0 ⊢
    have hl0 := abs_pos.2 (hne a0).1
    have hle : |ar| ≤ |ap| := le_of_mul_le_mul_right h0 hl0
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hmaxM : ∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal Φ) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal Φ) rm a| := by
    intro r a
    obtain ⟨-, ⟨br, hbr⟩⟩ := hrow r
    obtain ⟨-, ⟨bm, hbm⟩⟩ := hrow rm
    have h0 := hM0 r
    rw [hbr, hbm, abs_mul, abs_mul] at h0 ⊢
    have hl0 := abs_pos.2 (hne a0).2
    have hle : |br| ≤ |bm| := le_of_mul_le_mul_right h0 hl0
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  obtain ⟨⟨r1, b1, hb1⟩, ⟨r2, b2, hb2⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU hcox
  refine ⟨rp, rm, hrows, hmaxP, hmaxM, ⟨b1, fun h0 => ?_⟩, ⟨b2, fun h0 => ?_⟩⟩
  · have := hmaxP r1 b1
    rw [h0, abs_zero] at this
    exact hb1 (abs_nonpos_iff.1 this)
  · have := hmaxM r2 b2
    rw [h0, abs_zero] at this
    exact hb2 (abs_nonpos_iff.1 this)

/-! ### Cost -/

/-- The steps of the row search: `2n` comparisons of `2n` steps and two exact signs each. -/
def cRowsMax (n s : ℕ) : ℕ := 2 * (n * (2 * n + 2 * SelC.sigP n s))

/-- **The cost of the maximizing rows** at a candidate order. -/
theorem cost_rowsMaxC_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (rowsMaxC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).cost ≤
      cRowsMax n (Nat.size (maxAbs B')) := by
  set s := Nat.size (maxAbs B')
  set β := betaW B'
  have hβ : β ≤ 2 ^ s := SelC.betaW_le_two_pow B'
  have hU := abs_companionAt_le B' σ
  set Φ := reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple with hΦ
  have hS1 : (1 : ℚ) ≤ (rowS Φ : ℚ) := by
    exact_mod_cast (show 1 ≤ rowS Φ by unfold rowS; omega)
  have hS0 : (0 : ℚ) ≤ (rowS Φ : ℚ) := by linarith
  have hSb : rowS Φ ≤ 2 ^ SelC.aS n s := (rowS_Phi_le hU).trans (SelC.Sb_le_two_pow hβ)
  have hlen := SelC.length_adjC Φ
  have hBs : ∀ k r a, |((LinAlg.adjC n Φ).val.getD k 0) r a| ≤ (betaB n β : ℤ) :=
    fun k r a => abs_adjC_le hU k r a
  have hsig : ∀ G : List ℤ, G.length ≤ n → Exact.lnorm G ≤ ((2 ^ SelC.cZ n s : ℕ) : ℤ) →
      Exact.signCost n 1 (rowS Φ : ℚ) 0 (rowS Φ : ℚ) (1 * n - 1) G ≤ SelC.sigP n s := by
    intro G hl hlam
    refine (Exact.signCost_le n 1 (1 * n - 1) G hS1 hS0 hl hlam).trans ?_
    exact SelC.signCostB_le_sigB n n (1 * n - 1) hSb le_rfl
  have hlam2 : 2 * ((n * betaB n β : ℕ) : ℤ) ≤ ((2 ^ SelC.cZ n s : ℕ) : ℤ) := by
    have h1 : 2 * (n * betaB n β) ≤ 2 ^ SelC.cZ n s := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0]; simp
      have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      calc 2 * (n * betaB n β) ≤ 2 * (2 ^ n * 2 ^ SelC.bB n s) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hn (SelC.betaB_le_two_pow hβ))
        _ = 2 ^ (n + SelC.bB n s + 1) := by ring
        _ ≤ 2 ^ SelC.cZ n s := Nat.pow_le_pow_right (by norm_num) (by unfold SelC.cZ; nlinarith)
    exact_mod_cast h1
  -- the entries
  have hE : ∀ (E : Fin n → List ℤ), (∀ r, (E r).length ≤ n ∧ Exact.lnorm (E r) ≤ ((n * betaB n β : ℕ) : ℤ)) →
      ∀ r b, (cmpRow B' σ (LinAlg.berk n Φ) E r b).cost ≤ 2 * n + 2 * SelC.sigP n s := by
    intro E hE r b
    have key : (cmpRow B' σ (LinAlg.berk n Φ) E r b).cost = 2 * n +
        (Exact.signCost n 1 (rowS Φ : ℚ) 0 (rowS Φ : ℚ) (1 * n - 1) (LP.add (E r) (LP.scale (-1) (E b))) +
          (Exact.signCost n 1 (rowS Φ : ℚ) 0 (rowS Φ : ℚ) (1 * n - 1) (LP.add (E r) (E b)) + 0)) := by
      simp only [cmpRow, cost_bind, cost_tick, cost_pure]; rfl
    rw [key]
    have hr := hE r; have hb := hE b
    have h1 : Exact.signCost n 1 (rowS Φ : ℚ) 0 (rowS Φ : ℚ) (1 * n - 1) (LP.add (E r) (LP.scale (-1) (E b))) ≤
        SelC.sigP n s := by
      refine hsig _ ?_ ?_
      · rw [Exact.length_add, Exact.length_scale]; exact max_le hr.1 hb.1
      · refine (Exact.lnorm_add _ _).trans ?_
        rw [Exact.lnorm_scale]
        have : |(-1 : ℤ)| = 1 := by norm_num
        rw [this, one_mul]
        linarith [hr.2, hb.2]
    have h2 : Exact.signCost n 1 (rowS Φ : ℚ) 0 (rowS Φ : ℚ) (1 * n - 1) (LP.add (E r) (E b)) ≤ SelC.sigP n s := by
      refine hsig _ ?_ ?_
      · rw [Exact.length_add]; exact max_le hr.1 hb.1
      · refine (Exact.lnorm_add _ _).trans ?_
        linarith [hr.2, hb.2]
    omega
  unfold rowsMaxC
  split_ifs with hn
  · simp only [cost_bind, cost_pure]
    have hP := cost_argmaxC_le _ (hE (fun r => Sel.adjEntry (LinAlg.adjC n Φ).val r ⟨0, hn⟩)
      (fun r => ⟨(SelC.adjEntry_length _ r _).trans hlen.le, by
        refine (SelC.adjEntry_lnorm _ r _ (fun k => hBs k r _)).trans ?_; rw [hlen]⟩)) (List.finRange n) ⟨0, hn⟩
    have hM := cost_argmaxC_le _ (hE (fun r => adjEntryM (LinAlg.adjC n Φ).val r ⟨0, hn⟩)
      (fun r => ⟨(adjEntryM_length _ r _).trans hlen.le, by
        refine (adjEntryM_lnorm _ r _ (fun k => hBs k r _)).trans ?_; rw [hlen]⟩)) (List.finRange n) ⟨0, hn⟩
    rw [List.length_finRange] at hP hM
    unfold cRowsMax
    omega
  · simp

end QuiverMutation.E2E.A
