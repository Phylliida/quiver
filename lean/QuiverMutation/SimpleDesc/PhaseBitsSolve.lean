import QuiverMutation.SimpleDesc.PhaseBits
import QuiverMutation.SimpleDesc.PhaseBitsSolveStep

/-!
# PHASE bit sizes: the internal rationals of the fold's linear solve (`PHASE-PROOF.md` §11 "Bits")

`phaseBits_fold` (PBITS) bounds the output `w = G_FF⁻¹ p_F` of `Affine.gsolve` in a rounded fold; here every
rational computed **inside** the solver is bounded. The fold calls
`gsolve k (fun a b => G (F.get a) (F.get b)) (fun a => p_W (F.get a))` (`Ctx.fvec`, `F = c.delList J d`,
`k = F.length ≤ n`) on an injective integer system with `|G_lm| ≤ 12` on `J` (`AffSit.G_le`, `AffSit.inj`) and
`|p_W| ≤ K²` (`AffSit.tp`). By `gsolve_bits` (Chio/Bareiss: entries after elimination are ratios of minors of
`[G_FF | p_F]`) every value of every level of the recursion has denominator and absolute numerator at most
`gB k 12 K² = (k+1)·(k!·12^k·K²)² ≤ lam^743 ≤ bitV s n Z`.

* `solve_gB_le`: `gB k 12 (max …) ≤ lam^743` at a reachable context;
* **`phaseBits_solve`** (headline; the hypotheses of `phaseBits_fold`, without the sign condition on the level,
  which the solve does not use): at every level `(M, r)` of the recursion of the fold's `gsolve` (`GLevel`, size
  `k' + 1`), a pivot row exists (`find?` succeeds), and for the pivot row `i` every value listed in `StepB M r i`
  (entries, pivot quotients, elimination products, reduced entries and right-hand sides, the recursive solution,
  back-substitution products, every partial sum, the differences, the final quotient, the level's output) has
  denominator and absolute numerator `≤ bitV s n Z` (hence also absolute value `≤ bitV s n Z`, `RatB.abs_le`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset Affine

variable {n : ℕ}

/-- The solver bound at a reachable context: `(k+1)·(k!·12^k·max(K²,1))² ≤ lam^743` for `k ≤ n`, `0 ≤ K ≤ lam^183`. -/
lemma solve_gB_le {s Z k : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (hk : k ≤ n) {K : ℤ} (hK0 : 0 ≤ K)
    (hK : K ≤ lam s n Z ^ 183) : gB k 12 (K ^ 2) ≤ lam s n Z ^ 743 := by
  have hL1 := lam_one (s := s) hn hZ
  have hL0 : 0 ≤ lam s n Z := by linarith
  have hdB : (k.factorial : ℤ) * 12 ^ k ≤ lam s n Z ^ 5 := by
    refine le_trans ?_ (detB_le (n := n) (s := s) hZ)
    unfold detB
    have h1 : (k.factorial : ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
    have h2 : (12 : ℤ) ^ k ≤ 12 ^ n := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hmax : max (K ^ 2) 1 ≤ lam s n Z ^ 366 := by
    refine max_le ?_ (one_le_pow₀ hL1)
    calc K ^ 2 ≤ (lam s n Z ^ 183) ^ 2 := by gcongr
      _ = lam s n Z ^ 366 := by ring
  have hg0 : 0 ≤ gbeta k 12 (K ^ 2) := by
    unfold gbeta; have : (0 : ℤ) ≤ max (K ^ 2) 1 := le_trans zero_le_one (le_max_right _ _); positivity
  have hg : gbeta k 12 (K ^ 2) ≤ lam s n Z ^ 371 := by
    unfold gbeta
    calc (k.factorial : ℤ) * 12 ^ k * max (K ^ 2) 1 ≤ lam s n Z ^ 5 * lam s n Z ^ 366 :=
          mul_le_mul hdB hmax (le_trans zero_le_one (le_max_right _ _)) (pow_nonneg hL0 _)
      _ = lam s n Z ^ 371 := by ring
  have hk1 : (k : ℤ) + 1 ≤ lam s n Z := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : (2 : ℤ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
    have h3 : (k : ℤ) < 2 ^ k := by exact_mod_cast h1
    linarith [two_pow_n_le (n := n) (s := s) hZ]
  unfold gB
  calc ((k : ℤ) + 1) * gbeta k 12 (K ^ 2) ^ 2 ≤ lam s n Z * (lam s n Z ^ 371) ^ 2 := by gcongr
    _ = lam s n Z ^ 743 := by ring

section Headline

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z)
include hU hs hZ

/-- **Bits inside the fold's linear solve** (`PHASE-PROOF.md` §11): at every level `(M, r)` (size `k' + 1`) of the
recursion of `Affine.gsolve` called by the rounded fold on `G_FF w = p_F` (`Ctx.fvec`, `F = c.delList J d`), the
pivot search succeeds, and for the pivot row every value computed at that level (`StepB`: entries, pivot quotients,
elimination products, reduced entries and right-hand sides, the recursive solution, back-substitution products,
every partial sum and difference, the final quotient, the level's output) has denominator and absolute numerator
at most `bitV s n Z = 2^(2000·(size s + n²Z²))`. Hypotheses: those of `phaseBits_fold` (the sign `0 < L` of the
level is not needed). -/
theorem phaseBits_solve {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : TP c W₀ A W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
    {J : Finset (Fin n)} (hJ : J = comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b)
    {k' : ℕ} {M : Fin (k' + 1) → Fin (k' + 1) → ℚ} {r : Fin (k' + 1) → ℚ}
    (hl : GLevel (fun a a' => (c.G ((c.delList J d).get a) ((c.delList J d).get a') : ℚ))
      (fun a => (c.p W ((c.delList J d).get a) : ℚ)) (k' + 1) M r) :
    (∃ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i) ∧
    ∀ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i → StepB M r i (bitV s n Z) := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reach_ctx hU hs hZ hR hc
  have hAS : AffSit c (ctxKval s n Z) W J d := by subst hJ hd; exact AffSit.of hK hP hgi hj haff
  obtain ⟨-, -, -, hp, -, -⟩ := hAS.tp
  have hinj := hAS.inj
  refine ⟨GLevel.find_some hinj hl, fun i hf => ?_⟩
  have h1 := gsolve_bits (c.foldN J d) (fun a => c.p W ((c.delList J d).get a)) (a := 12) (b := ctxKval s n Z ^ 2)
    (by norm_num) hAS.foldN_le (fun a => hp _) hinj hl hf
  refine h1.mono (le_bitV hn hZ1 (k := 743) (by norm_num) ?_)
  exact solve_gB_le hn hZ1 (delList_length_le c J d) hK0 hKl

end Headline

end QuiverMutation.SimpleDesc.Phase
