import QuiverMutation.SimpleDesc.EvictBitsStep
import QuiverMutation.SimpleDesc.EvictCostWMain

/-!
# LEVICT bit sizes: the budgeted rule `descendEvWK` (`LEVICT-PROOF.md` §8.3, §7)

The budgeted rule (`descendEvWK`, `EvictCostWOuter.lean`) runs the worklist rule with three global counters. Its
outer states are `ReachEv F.work` states (`descendEvWK_reach`, `stepEvL3_next`), its calls evaluate `sel` at the
selection states of the unbudgeted call (`evLoopL3_ok`), so all values of `EvictBits.lean`/`EvictBitsStep.lean`
bound it. Its additional values:

* the **incidence test** `foldInc` (`EvictIncDefs.lean`): `IsLarge` compares `256·|C|·L²` with the coordinate norm
  `cnorm = Σ_a p_a w_a` (`w = G_FF⁻¹ p_F`, the fold's `gsolve` output, `Ctx.foldW`). `cnorm_bits`: every partial sum
  `Σ_{a ∈ S} p_a w_a` (in particular each term and `cnorm` itself) has denominator dividing `det G_FF`
  (`≤ n!·12^n`) and absolute numerator `≤ n·K²·dn n·K²`; `evBits_cnorm`: all `≤ bitV`, and `256·|C|·L² ≤ bitV`;
* the **counters**: `evBits_budget`: the standard budgets `2²⁵n³Z`, `2²⁸n³Z`, `4096·b²·n³Z` and `2^Z` (the
  admission fuel of `evFuel`) are `≤ bitV`, so are all remaining budgets and accumulated counts (they are bounded
  by the budgets, `descendEvL3_cnt_le`); per selection step `evN < F.prune` (`prune_evs_lt`), `admN ≤ 1`,
  `incN ≤ n`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase Affine

variable {n : ℕ}

/-- **The coordinate norm and its partial sums** in an affine situation: for every set `S` of indices of the
deleted block, `x = Σ_{a ∈ S} p_a w_a` has `det G_FF · x ∈ ℤ`, so `den x ≤ n!·12^n`, and
`|num x|, |x| ≤ n·K²·dn n·K²`. -/
theorem cnorm_bits {c : Ctx n} {K : ℤ} {W : Vec n} {J : Finset (Fin n)} {d : Vec n} (h : AffSitE c K W J d)
    (S : Finset (Fin (c.delList J d).length)) :
    ((∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a).den : ℤ) ≤ detB n ∧
    |(∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a).num| ≤ n * K ^ 2 * (dn n * K ^ 2) ∧
    |∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a| ≤ n * K ^ 2 * (dn n * K ^ 2) := by
  classical
  obtain ⟨-, -, -, hp, -, -⟩ := h.tp
  have hkn : (c.delList J d).length ≤ n := delList_length_le c J d
  have hsol : ∀ i, ∑ j, ((c.foldN J d i j : ℤ) : ℚ) * c.foldW J d W j =
      ((c.p W ((c.delList J d).get i) : ℤ) : ℚ) := gsolve_spec _ _ _ h.inj
  obtain ⟨hdet, hdetle, hz⟩ := solve_bound (c.foldN J d) h.inj (fun i => c.p W ((c.delList J d).get i)) hsol
    (C := 12) (R := K ^ 2) (by norm_num) h.foldN_le (fun i => hp _)
  choose z hze hzle using hz
  have hdB : ((c.delList J d).length.factorial : ℤ) * 12 ^ (c.delList J d).length ≤ detB n := by
    unfold detB
    have h1 : ((c.delList J d).length.factorial : ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hkn
    have h2 : (12 : ℤ) ^ (c.delList J d).length ≤ 12 ^ n := pow_le_pow_right₀ (by norm_num) hkn
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hK2 : (0 : ℤ) ≤ K ^ 2 := by positivity
  have hdn : ((c.delList J d).length : ℤ) * ((c.delList J d).length.factorial * 12 ^ (c.delList J d).length) *
      K ^ 2 ≤ dn n * K ^ 2 := by
    rw [dn_eq]
    apply mul_le_mul_of_nonneg_right _ hK2
    exact mul_le_mul (by exact_mod_cast hkn) hdB (by positivity) (by positivity)
  have hdet1 : (1 : ℤ) ≤ |(c.foldN J d).det| := Int.one_le_abs hdet
  have hZx : ((∑ a ∈ S, c.p W ((c.delList J d).get a) * z a : ℤ) : ℚ) = ((c.foldN J d).det : ℚ) *
      ∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a := by
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Int.cast_mul, hze a]; ring
  have hdn0 : 0 ≤ dn n * K ^ 2 := mul_nonneg (dn_nonneg n) hK2
  have hZb : |∑ a ∈ S, c.p W ((c.delList J d).get a) * z a| ≤ n * K ^ 2 * (dn n * K ^ 2) := by
    have h1 : |∑ a ∈ S, c.p W ((c.delList J d).get a) * z a| ≤
        ∑ a ∈ S, |c.p W ((c.delList J d).get a) * z a| := abs_sum_le_sum_abs _ _
    have h2 : ∀ a ∈ S, |c.p W ((c.delList J d).get a) * z a| ≤ K ^ 2 * (dn n * K ^ 2) := fun a _ => by
      rw [abs_mul]; exact mul_le_mul (hp _) (le_trans (hzle a) hdn) (abs_nonneg _) hK2
    have h3 : ∑ a ∈ S, |c.p W ((c.delList J d).get a) * z a| ≤ S.card * (K ^ 2 * (dn n * K ^ 2)) := by
      have := sum_le_sum h2; simpa using this
    have h4 : (S.card : ℤ) ≤ n := by
      have := card_le_univ S; simp only [Fintype.card_fin] at this; exact_mod_cast this.trans hkn
    have h5 : (S.card : ℤ) * (K ^ 2 * (dn n * K ^ 2)) ≤ n * (K ^ 2 * (dn n * K ^ 2)) :=
      mul_le_mul_of_nonneg_right h4 (mul_nonneg hK2 hdn0)
    linarith
  obtain ⟨hden, hnum⟩ := rat_den_num_le hdet hZx
  refine ⟨le_trans hden (le_trans hdetle hdB), le_trans hnum hZb, ?_⟩
  set x : ℚ := ∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a with hx
  set Zs : ℤ := ∑ a ∈ S, c.p W ((c.delList J d).get a) * z a with hZs
  have hDq : (1 : ℚ) ≤ |((c.foldN J d).det : ℚ)| := by rw [← Int.cast_abs]; exact_mod_cast hdet1
  have e : |(Zs : ℚ)| = |((c.foldN J d).det : ℚ)| * |x| := by rw [hZx, abs_mul]
  have hxZ : |x| ≤ |(Zs : ℚ)| := by
    rw [e]; nlinarith [abs_nonneg x]
  have hZq : |(Zs : ℚ)| ≤ ((n * K ^ 2 * (dn n * K ^ 2) : ℤ) : ℚ) := by
    rw [← Int.cast_abs]; exact_mod_cast hZb
  push_cast at hZq
  linarith

/-- The pruning of one admission makes fewer events than its fuel. -/
lemma prune_evs_lt (c : Ctx n) (F : EvFuel) (x : Fin n) :
    ∀ (k : ℕ) (A A' : Finset (Fin n)) (b : Vec n) (evs : List (Finset (Fin n))),
      prune c F x k A = .ok A' b evs → evs.length < k
  | 0, _, _, _, _, h => by simp [prune] at h
  | k + 1, A, A', b, evs, h => by
    unfold prune at h
    split at h
    · simp only [PR.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h; simp
    · split at h
      · rename_i A'' b' evs' hp
        simp only [PR.ok.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        have := prune_evs_lt c F x k _ A'' b' evs' hp
        simp only [List.length_cons]; omega
      · simp at h
    · simp at h

section Headline

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

/-- **Bits of the incidence test** (`foldInc`/`IsLarge` of the budgeted rule) in an affine situation of step 5 from
a state: every partial sum `Σ_{a ∈ S} p_a w_a` of the coordinate norm (each term, and `cnorm` itself) has
denominator, absolute numerator and absolute value `≤ bitV`, and `|256·|C|·L²| ≤ bitV`. -/
theorem evBits_cnorm {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A₀ A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : StP c W₀ A₀ W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    {J : Finset (Fin n)} (hJ : J = Phase.comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b) :
    (∀ S : Finset (Fin (c.delList J d).length),
      ((∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a).den : ℤ) ≤ bitV s n Z ∧
      |(∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a).num| ≤ bitV s n Z ∧
      |∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a| ≤ bitV s n Z) ∧
    ((cnorm c J d W).den : ℤ) ≤ bitV s n Z ∧ |(cnorm c J d W).num| ≤ bitV s n Z ∧
    |cnorm c J d W| ≤ bitV s n Z ∧ |256 * (J.card : ℤ) * c.lev J d W ^ 2| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have hAS : AffSitE c (ctxKval s n Z) W J d := by
    subst hJ hd; exact AffSitE.of hK (W₀ := W₀) (A := A) hP hgi hj haff
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lamE s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  have hL0 : 0 ≤ lamE s n Z := by linarith
  have hK2 : ctxKval s n Z ^ 2 ≤ lamE s n Z ^ 366 := by
    calc ctxKval s n Z ^ 2 ≤ (lamE s n Z ^ 183) ^ 2 := by gcongr
      _ = lamE s n Z ^ 366 := by ring
  have hdn := dn_le (s := s) hn hZ1
  have hB : (n : ℤ) * ctxKval s n Z ^ 2 * (dn n * ctxKval s n Z ^ 2) ≤ lamE s n Z ^ 739 := by
    have := dn_nonneg n
    calc (n : ℤ) * ctxKval s n Z ^ 2 * (dn n * ctxKval s n Z ^ 2) ≤
          lamE s n Z * lamE s n Z ^ 366 * (lamE s n Z ^ 6 * lamE s n Z ^ 366) := by gcongr
      _ = lamE s n Z ^ 739 := by ring
  have hS : ∀ S : Finset (Fin (c.delList J d).length),
      ((∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a).den : ℤ) ≤ bitV s n Z ∧
      |(∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a).num| ≤ bitV s n Z ∧
      |∑ a ∈ S, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a| ≤ bitV s n Z := by
    intro S
    obtain ⟨h1, h2, h3⟩ := cnorm_bits hAS S
    refine ⟨hV 5 (by norm_num) _ (le_trans h1 (detB_le hZ1)), hV 739 (by norm_num) _ (le_trans h2 hB), ?_⟩
    have hb : ((n : ℤ) * ctxKval s n Z ^ 2 * (dn n * ctxKval s n Z ^ 2) : ℚ) ≤ ((bitV s n Z : ℤ) : ℚ) := by
      exact_mod_cast hV 739 (by norm_num) _ hB
    push_cast at hb
    linarith
  have hcn : cnorm c J d W = ∑ a ∈ univ, (c.p W ((c.delList J d).get a) : ℚ) * c.foldW J d W a := rfl
  obtain ⟨u1, u2, u3⟩ := hS univ
  refine ⟨hS, by rw [hcn]; exact u1, by rw [hcn]; exact u2, by rw [hcn]; exact u3, ?_⟩
  -- `256·|J|·L²`
  have hlev := hAS.lev_le
  have hcard : (J.card : ℤ) ≤ n := by exact_mod_cast (card_le_univ J).trans (by simp)
  have h256 : (256 : ℤ) ≤ lamE s n Z ^ 8 := cst_le hL2 8 (by norm_num)
  have h36 : (36 : ℤ) ≤ lamE s n Z ^ 6 := cst_le hL2 6 (by norm_num)
  have hl2 : c.lev J d W ^ 2 ≤ 36 * (n : ℤ) ^ 2 * ctxKval s n Z ^ 4 := by
    have := sq_abs (c.lev J d W)
    have h0 := abs_nonneg (c.lev J d W)
    nlinarith
  rw [abs_of_nonneg (by positivity)]
  refine hV 749 (by norm_num) _ ?_
  have hK4 : ctxKval s n Z ^ 4 ≤ lamE s n Z ^ 732 := by
    calc ctxKval s n Z ^ 4 ≤ (lamE s n Z ^ 183) ^ 4 := by gcongr
      _ = lamE s n Z ^ 732 := by ring
  calc 256 * (J.card : ℤ) * c.lev J d W ^ 2 ≤ 256 * n * (36 * (n : ℤ) ^ 2 * ctxKval s n Z ^ 4) := by
        have : (0 : ℤ) ≤ J.card := by positivity
        gcongr
    _ ≤ lamE s n Z ^ 8 * lamE s n Z * (lamE s n Z ^ 6 * lamE s n Z ^ 2 * lamE s n Z ^ 732) := by gcongr
    _ = lamE s n Z ^ 749 := by ring

omit hU hs hZ in
/-- **Bits of the counters of the budgeted rule**: the standard budgets and the admission fuel `2^Z` are `≤ bitV`
(hence so are all remaining budgets and accumulated counts, which never exceed them, `descendEvL3_cnt_le`), and per
selection step `evN < F.prune`, `admN ≤ 1`, `incN ≤ n`. -/
theorem evBits_budget (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) :
    ((2 ^ 25 * n ^ 3 * Z : ℕ) : ℤ) ≤ bitV s n Z ∧ ((2 ^ 28 * n ^ 3 * Z : ℕ) : ℤ) ≤ bitV s n Z ∧
    ((4096 * incB n ^ 2 * n ^ 3 * Z : ℕ) : ℤ) ≤ bitV s n Z ∧ (2 : ℤ) ^ Z ≤ bitV s n Z ∧
    ∀ (c : Ctx n) (F : EvFuel) (st : St n), evN c F st < F.prune + 1 ∧ admN c F st ≤ 1 ∧ incN c F st ≤ n := by
  have hL2 := lam_two (s := s) hn hZ1
  have hL0 : 0 ≤ lamE s n Z := by linarith
  have hnL := n_le_lam (s := s) (n := n) hZ1
  have hZL : (Z : ℤ) ≤ lamE s n Z := by
    have h1 : (Z : ℤ) < 2 ^ Z := by exact_mod_cast Nat.lt_two_pow_self
    linarith [twoZ_le_lam (s := s) (Z := Z) hn]
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lamE s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  have hb : (incB n : ℤ) ≤ 16 * n := by
    have h1 := incB_cube_le hn
    have h2 := incB_pos hn
    have : incB n ≤ incB n ^ 3 := Nat.le_self_pow (by norm_num) _
    exact_mod_cast le_trans this h1
  have h16 : (16 : ℤ) ≤ lamE s n Z ^ 4 := cst_le hL2 4 (by norm_num)
  have hbL : (incB n : ℤ) ≤ lamE s n Z ^ 5 := by
    calc (incB n : ℤ) ≤ 16 * n := hb
      _ ≤ lamE s n Z ^ 4 * lamE s n Z := by gcongr
      _ = lamE s n Z ^ 5 := by ring
  have h25 : (2 : ℤ) ^ 25 ≤ lamE s n Z ^ 25 := cst_le hL2 25 le_rfl
  have h28 : (2 : ℤ) ^ 28 ≤ lamE s n Z ^ 28 := cst_le hL2 28 le_rfl
  have h4096 : (4096 : ℤ) ≤ lamE s n Z ^ 12 := cst_le hL2 12 (by norm_num)
  refine ⟨hV 29 (by norm_num) _ ?_, hV 32 (by norm_num) _ ?_, hV 26 (by norm_num) _ ?_,
    hV 1 (by norm_num) _ (by simpa using twoZ_le_lam (s := s) (Z := Z) hn), fun c F st => ⟨?_, ?_, ?_⟩⟩
  · push_cast
    calc (2 : ℤ) ^ 25 * n ^ 3 * Z ≤ lamE s n Z ^ 25 * lamE s n Z ^ 3 * lamE s n Z := by gcongr
      _ ≤ lamE s n Z ^ 29 := by ring_nf; exact le_rfl
  · push_cast
    calc (2 : ℤ) ^ 28 * n ^ 3 * Z ≤ lamE s n Z ^ 28 * lamE s n Z ^ 3 * lamE s n Z := by gcongr
      _ = lamE s n Z ^ 32 := by ring
  · push_cast
    calc (4096 : ℤ) * incB n ^ 2 * n ^ 3 * Z ≤
          lamE s n Z ^ 12 * (lamE s n Z ^ 5) ^ 2 * lamE s n Z ^ 3 * lamE s n Z := by gcongr
      _ = lamE s n Z ^ 26 := by ring
  · unfold evN
    split_ifs
    · omega
    · split
      · rename_i A' b evs hp
        have := prune_evs_lt c F _ F.prune st.A A' b evs hp
        omega
      · omega
  · unfold admN; split_ifs
    · omega
    · split <;> omega
  · unfold incN
    split_ifs <;> (try split) <;>
      first | omega | exact le_trans (foldInc_le c F _ _ _) ((card_le_univ _).trans (by simp))

end Headline

end QuiverMutation.SimpleDesc.Evict
