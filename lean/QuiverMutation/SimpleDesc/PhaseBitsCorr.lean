import QuiverMutation.SimpleDesc.PhaseBitsFold

/-!
# PHASE bit sizes, part 4: the fold's translation and the corrections (`PHASE-PROOF.md` §4, §11 "Bits")

With `F₀ = fB n K = dn n · K² + 1` (`dn n = n·n!·12^n`) and `M₀ = mB n K = 445·n⁴·K³·F₀²`:

* `AffSit.fold_t`: the rounded coefficients `|f_l| ≤ F₀`; `|pᵀf| ≤ nK²F₀`; `|fᵀGf| ≤ 12n²F₀²` (also after the
  division by 2); `|L·(fᵀGf/2)| ≤ 72n³K²F₀²`; the coefficient `|cc| ≤ 73n³K²F₀²`; the translation
  `|t⁰_l| ≤ 444n³K²F₀²`; the total `1 + ‖W + t⁰‖₁ ≤ 445n⁴K²F₀²` and its pairings `≤ M₀` (`q⁰`);
* `CorrReach c J W₀ i W`: `W` is reached from `W₀` by `i` positive firings on `J` (the states of `corrLoop`,
  `corrLoop_reach`); `CorrReach.bound`: pairings on `J` grow by a factor `≤ 13` per correction (`|A_lm| ≤ 12`
  on `J`);
* `AffSit.fold_corr`: after `i` corrections, pairings on `J` `≤ 13^i M₀`, `1 + ‖W'‖₁ ≤ 2·13^i M₀`, all pairings and
  the signed height `≤ 2K·13^i M₀`; `AffSit.fold_end`: the same for the result of `corrLoop` with fuel `fc`
  (`i ≤ fc`), i.e. for the total whose height the fold tests (also in a final failing trial).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ} {c : Ctx n} {K : ℤ} {W : Vec n} {J : Finset (Fin n)} {d : Vec n}

/-- The bound `F₀ = dn n · K² + 1` on the rounded coefficients. -/
def fB (n : ℕ) (K : ℤ) : ℤ := dn n * K ^ 2 + 1

/-- The bound `M₀ = 445·n⁴·K³·F₀²` on the pairings at the start of the corrections. -/
def mB (n : ℕ) (K : ℤ) : ℤ := 445 * n ^ 4 * K ^ 3 * fB n K ^ 2

lemma dn_nonneg (n : ℕ) : 0 ≤ dn n := by unfold dn; positivity

lemma mB_nonneg (n : ℕ) {K : ℤ} (hK : 0 ≤ K) : 0 ≤ mB n K :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hK 3)) (sq_nonneg _)

lemma fB_one (n : ℕ) (K : ℤ) : 1 ≤ fB n K := by
  unfold fB; have := dn_nonneg n; nlinarith [sq_nonneg K]

/-- **The translation part of the fold** (`t⁰ = L f + cc d`) and the start of the corrections. -/
theorem AffSit.fold_t (h : AffSit c K W J d) (hL : 0 < c.lev J d W) :
    (∀ l, |c.fvec J d W l| ≤ fB n K) ∧
    |∑ l ∈ J, c.p W l * c.fvec J d W l| ≤ n * K ^ 2 * fB n K ∧
    |∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m| ≤ 12 * n ^ 2 * fB n K ^ 2 ∧
    |(∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2| ≤ 12 * n ^ 2 * fB n K ^ 2 ∧
    |c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤
      72 * n ^ 3 * K ^ 2 * fB n K ^ 2 ∧
    |(∑ l ∈ J, c.p W l * c.fvec J d W l) -
      c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤
      73 * n ^ 3 * K ^ 2 * fB n K ^ 2 ∧
    (∀ l, |c.foldT J d W l| ≤ 444 * n ^ 3 * K ^ 2 * fB n K ^ 2) ∧
    1 + nrm (W + c.foldT J d W) ≤ 445 * n ^ 4 * K ^ 2 * fB n K ^ 2 ∧
    ∀ m, |c.p (W + c.foldT J d W) m| ≤ mB n K := by
  obtain ⟨-, -, hn1, hp, -, -⟩ := h.tp
  have hK := h.ctx.two
  have hK0 : 0 ≤ K := by linarith
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast h.ctx.n_pos
  have hd := h.d_range
  have hF1 := fB_one n K
  set F₀ := fB n K with hF₀
  set f := c.fvec J d W with hfdef
  set L := c.lev J d W with hLdef
  have hLb := h.lev_le
  -- the rounded coefficients
  have hf : ∀ l, |f l| ≤ F₀ := fun l => by
    by_cases hl : l ∈ c.delList J d
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hl
      have hw := ((h.fold_w hL).2.2 a).1
      rw [hfdef, fvec_get]
      have hLq : (1 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
      have h1 := abs_roundQ_le (c.foldW J d W a / (L : ℚ))
      have h2 : |c.foldW J d W a / (L : ℚ)| ≤ |c.foldW J d W a| := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℚ) < L)]
        exact div_le_self (abs_nonneg _) hLq
      have h3 : |((roundQ (c.foldW J d W a / (L : ℚ)) : ℤ) : ℚ)| ≤ ((dn n * K ^ 2 + 1 : ℤ) : ℚ) := by
        push_cast; push_cast at hw; linarith
      rw [← Int.cast_abs] at h3
      exact_mod_cast h3
    · rw [hfdef, fvec_out c J d W hl]; simp; linarith
  have hF0 : 0 ≤ F₀ := by linarith
  -- `pᵀ f`
  have hS1 : |∑ l ∈ J, c.p W l * f l| ≤ n * K ^ 2 * F₀ := by
    have := abs_sum_le_card (J := J) (f := fun l => c.p W l * f l) (X := K ^ 2 * F₀) (mul_nonneg (sq_nonneg K) hF0)
      fun l _ => by rw [abs_mul]; exact mul_le_mul (hp l) (hf l) (abs_nonneg _) (by positivity)
    linarith
  -- `fᵀ G f`
  have hinner : ∀ l ∈ J, |∑ m ∈ J, f l * c.G l m * f m| ≤ n * (12 * F₀ ^ 2) := fun l hl =>
    abs_sum_le_card (by positivity) fun m hm => by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hf l) (h.G_le hl hm) (abs_nonneg _) hF0
      have h2 := mul_le_mul h1 (hf m) (abs_nonneg _) (mul_nonneg hF0 (by norm_num))
      linarith
  have hS2 : |∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m| ≤ 12 * n ^ 2 * F₀ ^ 2 := by
    have := abs_sum_le_card (J := J) (f := fun l => ∑ m ∈ J, f l * c.G l m * f m) (X := n * (12 * F₀ ^ 2))
      (by positivity) hinner
    linarith
  set S2 := ∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m with hS2def
  have hS2h : |S2 / 2| ≤ 12 * n ^ 2 * F₀ ^ 2 := le_trans (Int.abs_ediv_le_abs _ _) hS2
  have hLS : |L * (S2 / 2)| ≤ 72 * n ^ 3 * K ^ 2 * F₀ ^ 2 := by
    rw [abs_mul]
    calc |L| * |S2 / 2| ≤ (6 * n * K ^ 2) * (12 * n ^ 2 * F₀ ^ 2) :=
          mul_le_mul hLb hS2h (abs_nonneg _) (by positivity)
      _ = 72 * n ^ 3 * K ^ 2 * F₀ ^ 2 := by ring
  have hnF : (n : ℤ) * K ^ 2 * F₀ ≤ n ^ 3 * K ^ 2 * F₀ ^ 2 := by
    have h1 : (n : ℤ) ≤ n ^ 3 := by nlinarith
    have h2 : F₀ ≤ F₀ ^ 2 := by nlinarith
    have h3 : (0 : ℤ) ≤ K ^ 2 := by positivity
    calc (n : ℤ) * K ^ 2 * F₀ ≤ n ^ 3 * K ^ 2 * F₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h3) hF0
      _ ≤ n ^ 3 * K ^ 2 * F₀ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  set cc := (∑ l ∈ J, c.p W l * f l) - L * (S2 / 2) with hccdef
  have hcc : |cc| ≤ 73 * n ^ 3 * K ^ 2 * F₀ ^ 2 := by
    calc |cc| ≤ |∑ l ∈ J, c.p W l * f l| + |L * (S2 / 2)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hT : ∀ l, c.foldT J d W l = L * f l + cc * d l := fun l => rfl
  have hTb : ∀ l, |c.foldT J d W l| ≤ 444 * n ^ 3 * K ^ 2 * F₀ ^ 2 := fun l => by
    rw [hT]
    have h1 : |L * f l| ≤ 6 * n * K ^ 2 * F₀ := by
      rw [abs_mul]; exact mul_le_mul hLb (hf l) (abs_nonneg _) (by positivity)
    have h2 : |cc * d l| ≤ 73 * n ^ 3 * K ^ 2 * F₀ ^ 2 * 6 := by
      rw [abs_mul, abs_of_nonneg (hd l).1]; exact mul_le_mul hcc (hd l).2 (hd l).1 (by positivity)
    calc |L * f l + cc * d l| ≤ |L * f l| + |cc * d l| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hTn : nrm (c.foldT J d W) ≤ n * (444 * n ^ 3 * K ^ 2 * F₀ ^ 2) := by
    have := abs_sum_le_card (J := univ) (f := fun l => |c.foldT J d W l|) (X := 444 * n ^ 3 * K ^ 2 * F₀ ^ 2)
      (by positivity) (fun l _ => by rw [abs_abs]; exact hTb l)
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at this
    exact this
  have hWT : 1 + nrm (W + c.foldT J d W) ≤ 445 * n ^ 4 * K ^ 2 * F₀ ^ 2 := by
    have h1 := nrm_add_le W (c.foldT J d W)
    have h2 : K ≤ n ^ 4 * K ^ 2 * F₀ ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 4 := one_le_pow₀ hn
      have : (1 : ℤ) ≤ F₀ ^ 2 := one_le_pow₀ hF1
      have : K ≤ K ^ 2 := by nlinarith
      have : (1 : ℤ) ≤ n ^ 4 * F₀ ^ 2 := by nlinarith
      nlinarith [sq_nonneg K]
    nlinarith
  refine ⟨hf, hS1, hS2, hS2h, hLS, hcc, hTb, hWT, fun m => ?_⟩
  calc |c.p (W + c.foldT J d W) m| ≤ K * (1 + nrm (W + c.foldT J d W)) := h.ctx.p_le _ m
    _ ≤ K * (445 * n ^ 4 * K ^ 2 * F₀ ^ 2) := mul_le_mul_of_nonneg_left hWT hK0
    _ = mB n K := by rw [mB]; ring

/-! ### The corrections -/

/-- `W` is reached from `W₀` by `i` positive firings at labels of `J` (the states of the correction loop). -/
inductive CorrReach (c : Ctx n) (J : Finset (Fin n)) (W₀ : Vec n) : ℕ → Vec n → Prop
  | zero : CorrReach c J W₀ 0 W₀
  | succ {i : ℕ} {W : Vec n} {l : Fin n} : CorrReach c J W₀ i W → l ∈ J → 0 < c.p W l →
      CorrReach c J W₀ (i + 1) (c.fire W l)

/-- The result of `corrLoop` with fuel `f` from a state with `i` corrections has at most `i + f` corrections. -/
lemma corrLoop_reach (c : Ctx n) (J : Finset (Fin n)) (W₀ : Vec n) :
    ∀ (f i : ℕ) (W W' : Vec n), CorrReach c J W₀ i W → c.corrLoop J f W = some W' →
      ∃ i', i' ≤ i + f ∧ CorrReach c J W₀ i' W'
  | 0, _, _, _, _, h => by simp [Ctx.corrLoop] at h
  | f + 1, i, W, W', hR, h => by
    unfold Ctx.corrLoop at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨i, by omega, hR⟩
    · rename_i l hl
      have := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨i', hi', hR'⟩ := corrLoop_reach c J W₀ f (i + 1) _ W' (hR.succ this.1 this.2) h
      exact ⟨i', by omega, hR'⟩

/-- **Growth along the corrections**: pairings on `J` grow by a factor `≤ 13` per firing. -/
lemma CorrReach.bound (hG : ∀ l ∈ J, ∀ m ∈ J, |c.G l m| ≤ 12) {W₀ : Vec n} {M₀ : ℤ} (hM0 : 0 ≤ M₀)
    (hM : ∀ m ∈ J, |c.p W₀ m| ≤ M₀) {i : ℕ} {W' : Vec n} (hR : CorrReach c J W₀ i W') :
    (∀ m ∈ J, |c.p W' m| ≤ 13 ^ i * M₀) ∧ nrm W' ≤ nrm W₀ + 13 ^ i * M₀ := by
  induction hR with
  | zero => exact ⟨fun m hm => by simpa using hM m hm, by simp; linarith⟩
  | succ hR' hl hpos ih =>
    rename_i i W l
    obtain ⟨ih1, ih2⟩ := ih
    have h13 : (0 : ℤ) ≤ 13 ^ i * M₀ := mul_nonneg (by positivity) hM0
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [p_fire]
      have h1 := ih1 m hm
      have h2 := ih1 l hl
      have h3 := hG l hl m hm
      calc |c.p W m - c.p W l * c.G l m| ≤ |c.p W m| + |c.p W l * c.G l m| := abs_sub _ _
        _ ≤ 13 ^ i * M₀ + 13 ^ i * M₀ * 12 := by
            rw [abs_mul]
            have := mul_le_mul h2 h3 (abs_nonneg _) h13
            linarith
        _ = 13 ^ (i + 1) * M₀ := by ring
    · have h1 := nrm_fire c W l
      have h2 := ih1 l hl
      calc nrm (c.fire W l) ≤ nrm W₀ + 13 ^ i * M₀ + 13 ^ i * M₀ := by linarith
        _ ≤ nrm W₀ + 13 ^ (i + 1) * M₀ := by rw [pow_succ]; nlinarith

/-- **The states of the corrections**: after `i` corrections, pairings on `J` are `≤ 13^i M₀`,
`1 + ‖W'‖₁ ≤ 2·13^i M₀`, and all pairings and the signed height are `≤ 2K·13^i M₀`. -/
theorem AffSit.fold_corr (h : AffSit c K W J d) (hL : 0 < c.lev J d W) {i : ℕ} {W' : Vec n}
    (hR : CorrReach c J (W + c.foldT J d W) i W') :
    (∀ m ∈ J, |c.p W' m| ≤ 13 ^ i * mB n K) ∧ 1 + nrm W' ≤ 2 * 13 ^ i * mB n K ∧
      (∀ m, |c.p W' m| ≤ 2 * K * 13 ^ i * mB n K) ∧ |c.ht W'| ≤ 2 * K * 13 ^ i * mB n K := by
  obtain ⟨-, -, -, -, -, -, -, hWT, hq⟩ := h.fold_t hL
  have hK := h.ctx.two
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ mB n K := mB_nonneg n hK0
  obtain ⟨h1, h2⟩ := CorrReach.bound (fun l hl m hm => h.G_le hl hm) hM0 (fun m _ => hq m) hR
  have h13 : (1 : ℤ) ≤ 13 ^ i := one_le_pow₀ (by norm_num)
  have hWTm : 445 * n ^ 4 * K ^ 2 * fB n K ^ 2 ≤ mB n K := by
    unfold mB
    have : (0 : ℤ) ≤ 445 * n ^ 4 * K ^ 2 * fB n K ^ 2 := by positivity
    nlinarith
  have hn : 1 + nrm W' ≤ 2 * 13 ^ i * mB n K := by nlinarith
  refine ⟨h1, hn, fun m => ?_, ?_⟩
  · calc |c.p W' m| ≤ K * (1 + nrm W') := h.ctx.p_le _ m
      _ ≤ K * (2 * 13 ^ i * mB n K) := mul_le_mul_of_nonneg_left hn hK0
      _ = 2 * K * 13 ^ i * mB n K := by ring
  · calc |c.ht W'| ≤ K * (1 + nrm W') := h.ctx.ht_le _
      _ ≤ K * (2 * 13 ^ i * mB n K) := mul_le_mul_of_nonneg_left hn hK0
      _ = 2 * K * 13 ^ i * mB n K := by ring

/-- **The total after the fold** (the result of `corrLoop` with fuel `fc`, whose height is tested): the bounds of
`fold_corr` with `i ≤ fc`. -/
theorem AffSit.fold_end (h : AffSit c K W J d) (hL : 0 < c.lev J d W) {fc : ℕ} {W' : Vec n}
    (hcl : c.corrLoop J fc (W + c.foldT J d W) = some W') :
    1 + nrm W' ≤ 2 * 13 ^ fc * mB n K ∧ (∀ m, |c.p W' m| ≤ 2 * K * 13 ^ fc * mB n K) ∧
      |c.ht W'| ≤ 2 * K * 13 ^ fc * mB n K := by
  obtain ⟨i, hi, hR⟩ := corrLoop_reach c J _ fc 0 _ W' CorrReach.zero hcl
  obtain ⟨-, h1, h2, h3⟩ := h.fold_corr hL hR
  have hK : 0 ≤ K := by linarith [h.ctx.two]
  have hM0 : 0 ≤ mB n K := mB_nonneg n hK
  have hle : (13 : ℤ) ^ i ≤ 13 ^ fc := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle' : 2 * 13 ^ i * mB n K ≤ 2 * 13 ^ fc * mB n K := by nlinarith
  have hle'' : 2 * K * 13 ^ i * mB n K ≤ 2 * K * 13 ^ fc * mB n K := by
    have := mul_le_mul_of_nonneg_left hle' hK; nlinarith
  exact ⟨le_trans h1 hle', fun m => le_trans (h2 m) hle'', le_trans h3 hle''⟩

end QuiverMutation.SimpleDesc.Phase
