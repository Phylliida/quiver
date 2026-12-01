import QuiverMutation.E2E.A_TwoCert

/-!
# E2E (A5): the cached root approximation, part 1 — the oracle and its exactness

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A3) "Cache the root approximation", and (A5).

`Exact.signOf` answers a query `G` by bisecting for `t = ρ^{1/q}` to the depth `precK G` that `G` needs and then
deciding by the value of `G` at the left end of the bracket (`signOf_eq_signAt`). The cached oracle splits the two:

* `rootCache … ℓ₀ λ₀` (`rootCacheC` with its charge in `A_CacheCost`): one bisection of depth `precKB ℓ₀ λ₀`, the depth
  that `signCostB` charges for polynomials of length `≤ ℓ₀` and `ℓ¹`-norm `≤ λ₀`, done once per run (or per seed:
  `t` depends only on the characteristic polynomial);
* `signCache … a₀ G`: if `G` has length `≤ ℓ₀` and norm `≤ λ₀` (`cacheHit`, a syntactic test), the decision `signAt`
  at the cached point `a₀`; otherwise the full `signOf` (the fallback, so the oracle is exact on every query);
* `cacheRaw` (an `Accel.RawO n`, as `Exact.rawOracle`) and `rawOC` (as `DecideW.rawO`, with the sign `sg`).

**Exactness.** `signAt_spec`: the decision at any rational `a` with `|a| ≤ S` and `|a − t| ≤ (hi − lo)/2^{precK G}`
is the sign of `V` whenever `G(t) = t^M V` (the argument of `signOf_spec`, with the bisection point replaced by `a`;
it needs only the Liouville data `c, w`). `precK_le_precKB` puts every cache hit within that precision
(`rootCache_spec`), so **`signCache_eq_signOf`**: under the hypotheses of `Exact.mkOracle`, the cached answer equals
the answer of `signOf` on every `G`. Hence **`cacheRaw_lin_val`/`cacheRaw_quad_val`** and
**`rawOC_lin_val`/`rawOC_quad_val`**: equal answers to `rawOracle`/`rawO` on every query. For the run lemmas:
`oracleOfVal` (an exact oracle transported along equal answers; every lemma about `O : Oracle φ` applies to it),
`mkCacheOracle` (raw part `cacheRaw`, `rfl`), and at a seed `seed_hyps`, **`rawOC_seed_val`** (equal answers at every
grid point) and **`oracle_data_cache`** (an exact oracle of `sg • ψ` whose raw part is `rawOC`, as `oracle_data` +
`exists_oracle`).
-/

namespace QuiverMutation.E2E.A

open Matrix Polynomial Exact DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Splitting `signOf` into the bisection and the decision -/

/-- The bisection depth `signOf` uses on `G`. -/
def precK (S lo hi : ℚ) (m : ℕ) (G : List ℤ) : ℕ :=
  Nat.size ((⌈(hi - lo) * 4 * G.length * ((lnorm G : ℚ) * S ^ G.length) /
    (1 / ((lnorm G : ℚ) * S ^ G.length) ^ m)⌉).toNat) + 1

/-- The bisection depth for every polynomial of length `≤ ℓ` and norm `≤ lam` (the `k` of `signCostB`). -/
def precKB (S lo hi : ℚ) (m ℓ lam : ℕ) : ℕ :=
  Nat.size ((⌈(hi - lo) * 4 * ℓ * ((lam : ℚ) * S ^ ℓ * ((lam : ℚ) * S ^ ℓ) ^ m)⌉).toNat) + 1

/-- **The decision of `signOf` at an approximation `a` of `t`.** -/
def signAt (S : ℚ) (m : ℕ) (a : ℚ) (G : List ℤ) : SignType :=
  if G.all (· == 0) then 0
  else
    let L : ℚ := 1 / ((lnorm G : ℚ) * S ^ G.length) ^ m
    let y : ℚ := LP.eval a G
    if |y| < L / 2 then 0 else if 0 < y then 1 else -1

/-- `signOf` is the decision at its own bisection point. -/
lemma signOf_eq_signAt (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m : ℕ) (G : List ℤ) :
    signOf fch d q S lo hi m G = signAt S m (bisect (rootTest fch d q) lo hi (precK S lo hi m G)).1 G := rfl

/-- Polynomials of length `≤ ℓ` and norm `≤ lam` need at most the depth `precKB ℓ lam`. -/
lemma precK_le_precKB {S lo hi : ℚ} (m : ℕ) {G : List ℤ} {ℓ lam : ℕ} (hS : 1 ≤ S) (hlh : lo ≤ hi)
    (hℓ : G.length ≤ ℓ) (hlam : lnorm G ≤ lam) : precK S lo hi m G ≤ precKB S lo hi m ℓ lam := by
  have hl0 := lnorm_nonneg G
  unfold precK precKB
  have hX : (lnorm G : ℚ) * S ^ G.length ≤ (lam : ℚ) * S ^ ℓ := by
    have h1 : (lnorm G : ℚ) ≤ lam := by exact_mod_cast hlam
    have h2 : S ^ G.length ≤ S ^ ℓ := pow_le_pow_right₀ hS hℓ
    have h3 : (0 : ℚ) ≤ lnorm G := by exact_mod_cast hl0
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hX0 : (0 : ℚ) ≤ (lnorm G : ℚ) * S ^ G.length := by
    have : (0 : ℚ) ≤ lnorm G := by exact_mod_cast hl0
    positivity
  set X := (lnorm G : ℚ) * S ^ G.length
  set X' := (lam : ℚ) * S ^ ℓ
  have hdiv : X / (1 / X ^ m) = X * X ^ m := by rw [one_div, div_inv_eq_mul]
  apply Nat.add_le_add_right
  apply Nat.size_le_size
  apply Int.toNat_le_toNat
  apply Int.ceil_mono
  rw [mul_div_assoc, hdiv]
  have hℓq : (G.length : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  have hXm : X * X ^ m ≤ X' * X' ^ m :=
    mul_le_mul hX (pow_le_pow_left₀ hX0 hX m) (by positivity) (hX0.trans hX)
  have hhl : (0 : ℚ) ≤ hi - lo := by linarith
  have : (hi - lo) * 4 * G.length ≤ (hi - lo) * 4 * ℓ := by
    apply mul_le_mul_of_nonneg_left hℓq; positivity
  calc (hi - lo) * 4 * G.length * (X * X ^ m) ≤ (hi - lo) * 4 * ℓ * (X * X ^ m) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ (hi - lo) * 4 * ℓ * (X' * X' ^ m) := mul_le_mul_of_nonneg_left hXm (by positivity)

/-- `precKB` is monotone in the norm bound. -/
lemma precKB_mono {S lo hi : ℚ} (m ℓ : ℕ) {lam lam' : ℕ} (hS : 0 ≤ S) (hlh : lo ≤ hi) (h : lam ≤ lam') :
    precKB S lo hi m ℓ lam ≤ precKB S lo hi m ℓ lam' := by
  unfold precKB
  have hX : (lam : ℚ) * S ^ ℓ ≤ (lam' : ℚ) * S ^ ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hX0 : (0 : ℚ) ≤ (lam : ℚ) * S ^ ℓ := by positivity
  apply Nat.add_le_add_right
  apply Nat.size_le_size
  apply Int.toNat_le_toNat
  apply Int.ceil_mono
  have hhl : (0 : ℚ) ≤ hi - lo := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul hX (pow_le_pow_left₀ hX0 hX m) (by positivity) (hX0.trans hX)

/-! ### The decision at an approximation is exact -/

/-- **`signAt` is exact** at every rational `a` with `|a| ≤ S` within `(hi − lo)/2^{precK G}` of `t`: if
`G(t) = t^M · V`, it returns the sign of `V`. (Only the Liouville data `c, w` of `signOf_spec` are needed.) -/
theorem signAt_spec {q : ℕ} (hq : 0 < q) {ρ t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) {S lo hi : ℚ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (htS : t ≤ S) (G : List ℤ) {a : ℚ} (haS : |(a : ℝ)| ≤ S)
    (hat : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ precK S lo hi (q * n - 1) G)
    {M : ℕ} {V : ℝ} (hGt : LP.eval t G = t ^ M * V) :
    signAt S (q * n - 1) a G = SignType.sign V := by
  unfold signAt
  have htN : 0 < t ^ M := pow_pos ht _
  by_cases hall : G.all (· == 0) = true
  · rw [if_pos hall]
    have h0 := eval_eq_zero_of_all t G hall
    rw [h0] at hGt
    have : V = 0 := by
      rcases mul_eq_zero.1 hGt.symm with h | h
      · exact absurd h htN.ne'
      · exact h
    rw [this, sign_zero]
  rw [if_neg hall]
  have hGne := toPoly_ne_zero_of_not_all G (by simpa using hall)
  have hk' : precK S lo hi (q * n - 1) G = Nat.size ((⌈(hi - lo) * 4 * G.length *
      ((lnorm G : ℚ) * S ^ G.length) / (1 / ((lnorm G : ℚ) * S ^ G.length) ^ (q * n - 1))⌉).toNat) + 1 := rfl
  set X : ℚ := (lnorm G : ℚ) * S ^ G.length with hX
  set L : ℚ := 1 / X ^ (q * n - 1) with hL
  set k := precK S lo hi (q * n - 1) G with hk
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hXR : norm1 (LP.toPoly G) * (S : ℝ) ^ (LP.toPoly G).natDegree ≤ (X : ℝ) := by
    rw [hX]; push_cast
    exact mul_le_mul (norm1_toPoly_le G) (pow_le_pow_right₀ hSR (natDegree_toPoly_le G))
      (by positivity) (by have : (0 : ℤ) ≤ lnorm G := List.sum_nonneg (by simp); exact_mod_cast this)
  have hX1 : (1 : ℝ) ≤ X := by
    have := one_le_mul_of_one_le_of_one_le (norm1_ge_one hGne) (one_le_pow₀ hSR (n := (LP.toPoly G).natDegree))
    linarith
  have hXq : (0 : ℚ) < X := by exact_mod_cast (lt_of_lt_of_le one_pos hX1)
  have hLq : (0 : ℚ) < L := by rw [hL]; positivity
  have hprec : (G.length : ℝ) * X * |(a : ℝ) - t| < (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by
    have hpow : ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat : ℝ) < 2 ^ k := by
      have := Nat.lt_size_self ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat)
      have h2k : 2 ^ Nat.size ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat) < 2 ^ k := by
        rw [hk']
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      exact_mod_cast this.trans h2k
    have hceil : ((hi - lo) * 4 * G.length * X / L : ℚ) ≤ (⌈(hi - lo) * 4 * G.length * X / L⌉).toNat := by
      have := Int.le_ceil ((hi - lo) * 4 * G.length * X / L)
      exact_mod_cast (this.trans (by exact_mod_cast (Int.self_le_toNat _)))
    have hq' : ((hi - lo) * 4 * G.length * X / L : ℝ) < 2 ^ k := by
      have := (show (((hi - lo) * 4 * G.length * X / L : ℚ) : ℝ) ≤
        ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat : ℝ) by exact_mod_cast hceil).trans_lt hpow
      push_cast at this ⊢; exact this
    have hL' : ((L : ℚ) : ℝ) = 1 / (X : ℝ) ^ (q * n - 1) := by rw [hL]; push_cast; ring
    have hLR : (0 : ℝ) < L := by exact_mod_cast hLq
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hlen : (0 : ℝ) ≤ G.length := Nat.cast_nonneg _
    have hXR0 : (0 : ℝ) ≤ X := by linarith
    calc (G.length : ℝ) * X * |(a : ℝ) - t| ≤ G.length * X * ((hi - lo) / 2 ^ k) :=
          mul_le_mul_of_nonneg_left hat (by positivity)
      _ < L / 4 := by
          rw [div_lt_iff₀ hLR] at hq'
          rw [mul_div_assoc', div_lt_iff₀ h2k]
          nlinarith
      _ = (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by rw [hL']
  have htS' : |t| ≤ S := by rw [abs_of_pos ht]; exact htS
  obtain ⟨hz, hs⟩ := sign_oracle_bd q hq c htq hw0 hw hSR hc (LP.toPoly G) hGne hXR
    (show ((LP.toPoly G).natDegree : ℝ) ≤ G.length by exact_mod_cast natDegree_toPoly_le G) haS htS' hprec
  have hya : ((LP.eval a G : ℚ) : ℝ) = aeval (a : ℝ) (LP.toPoly G) := by
    rw [eval_cast, LP.eval_eq]
  have hyt : aeval t (LP.toPoly G) = t ^ M * V := by
    rw [← LP.eval_eq]; exact hGt
  have hLR' : (((L / 2 : ℚ)) : ℝ) = (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by rw [hL]; push_cast; ring
  by_cases hsmall : |LP.eval a G| < L / 2
  · rw [if_pos hsmall]
    have hsR : |aeval (a : ℝ) (LP.toPoly G)| < (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by
      rw [← hya, ← hLR']; exact_mod_cast hsmall
    have h0 := hz.2 hsR
    rw [hyt] at h0
    have : V = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h htN.ne'
      · exact h
    rw [this, sign_zero]
  · rw [if_neg hsmall]
    have hnz : aeval t (LP.toPoly G) ≠ 0 := by
      intro h0
      apply hsmall
      have := hz.1 h0
      rw [← hya, ← hLR'] at this
      exact_mod_cast this
    have hsgn := hs hnz
    rw [hyt] at hnz hsgn
    have hpsi0 : V ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    have hpos_iff : 0 < V ↔ 0 < t ^ M * V :=
      ⟨fun h => mul_pos htN h, fun h => pos_of_mul_pos_right h htN.le⟩
    by_cases hy : 0 < LP.eval a G
    · rw [if_pos hy]
      have hyR : 0 < aeval (a : ℝ) (LP.toPoly G) := by rw [← hya]; exact_mod_cast hy
      have : 0 < V := hpos_iff.2 (hsgn.1 hyR)
      rw [sign_pos this]
    · rw [if_neg hy]
      have hyR : ¬ 0 < aeval (a : ℝ) (LP.toPoly G) := by rw [← hya]; exact_mod_cast hy
      have : ¬ 0 < V := fun h => hyR (hsgn.2 (hpos_iff.1 h))
      have hneg : V < 0 := lt_of_le_of_ne (not_lt.1 this) hpsi0
      rw [sign_neg hneg]

/-! ### The cache -/

/-- **The cached root**: the left end of the bracket after `precKB ℓ₀ λ₀` bisection steps. -/
def rootCache (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) : ℚ :=
  (bisect (rootTest fch d q) lo hi (precKB S lo hi m ℓ0 lam0)).1

/-- **The cached root is a good approximation**: `|a₀| ≤ S` and `|a₀ − t| ≤ (hi − lo)/2^{precKB ℓ₀ λ₀}`. -/
lemma rootCache_spec {fch : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    {S lo hi : ℚ} (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S) (m ℓ0 lam0 : ℕ) :
    |(rootCache fch d q S lo hi m ℓ0 lam0 : ℝ)| ≤ S ∧
      |(rootCache fch d q S lo hi m ℓ0 lam0 : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ precKB S lo hi m ℓ0 lam0 := by
  obtain ⟨h1, h2, h3⟩ := bracket_spec hq hmon hdeg hρ hdom ht htq (precKB S lo hi m ℓ0 lam0) hlo hhi
  have hlohi : lo ≤ hi := by
    have : (lo : ℝ) ≤ hi := hlo.trans hhi.le
    exact_mod_cast this
  have hb := bisect_bounds (rootTest fch d q) (precKB S lo hi m ℓ0 lam0) lo hi hlohi
  unfold rootCache
  set a := (bisect (rootTest fch d q) lo hi (precKB S lo hi m ℓ0 lam0)).1
  set b := (bisect (rootTest fch d q) lo hi (precKB S lo hi m ℓ0 lam0)).2
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast hlo0.trans hb.1
  have hS : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
  have hba : (b : ℝ) - a = ((hi : ℝ) - lo) / 2 ^ precKB S lo hi m ℓ0 lam0 := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h3
    push_cast at this; exact this
  constructor
  · rw [abs_of_nonneg ha0]; linarith
  · rw [abs_le]; constructor <;> linarith

/-- The cache hit test: length `≤ ℓ₀` and norm `≤ λ₀`. -/
def cacheHit (ℓ0 lam0 : ℕ) (G : List ℤ) : Prop := G.length ≤ ℓ0 ∧ lnorm G ≤ lam0

instance (ℓ0 lam0 : ℕ) (G : List ℤ) : Decidable (cacheHit ℓ0 lam0 G) := by unfold cacheHit; infer_instance

/-- **The cached sign**: the decision at the cached point `a₀` on a cache hit, the full `signOf` otherwise. -/
def signCache (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) (a0 : ℚ) (G : List ℤ) : SignType :=
  if cacheHit ℓ0 lam0 G then signAt S m a0 G else signOf fch d q S lo hi m G

/-- **Exactness for any good cached point.** -/
theorem signCache_eq_signOf_of {fch : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) {S lo hi : ℚ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    {ℓ0 lam0 : ℕ} {a0 : ℚ} (haS : |(a0 : ℝ)| ≤ S)
    (hat : |(a0 : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ precKB S lo hi (q * n - 1) ℓ0 lam0) (G : List ℤ) :
    signCache fch d q S lo hi (q * n - 1) ℓ0 lam0 a0 G = signOf fch d q S lo hi (q * n - 1) G := by
  unfold signCache
  split_ifs with hhit
  · have hGt : LP.eval t G = t ^ 0 * LP.eval t G := by simp
    rw [signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS G hGt]
    have hlh : lo ≤ hi := by
      have : (lo : ℝ) ≤ hi := hlo.trans hhi.le
      exact_mod_cast this
    have hk := precK_le_precKB (q * n - 1) hS hlh hhit.1 hhit.2
    have hhl : (0 : ℝ) ≤ (hi : ℝ) - lo := by linarith
    have hat' : |(a0 : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ precK S lo hi (q * n - 1) G :=
      hat.trans (div_le_div_of_nonneg_left hhl (by positivity) (pow_le_pow_right₀ (by norm_num) hk))
    have htS : t ≤ S := by
      have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
      linarith
    exact signAt_spec hq ht htq c hw0 hw hS hc htS G haS hat' hGt
  · rfl

/-- **The cached sign equals `signOf` on every query**, at the cached root `rootCache`. -/
theorem signCache_eq_signOf {fch : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) {S lo hi : ℚ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    (ℓ0 lam0 : ℕ) (G : List ℤ) :
    signCache fch d q S lo hi (q * n - 1) ℓ0 lam0 (rootCache fch d q S lo hi (q * n - 1) ℓ0 lam0) G =
      signOf fch d q S lo hi (q * n - 1) G := by
  obtain ⟨haS, hat⟩ := rootCache_spec hq hmon hdeg hρ hdom ht htq hlo0 hlo hhi hhiS (q * n - 1) ℓ0 lam0
  exact signCache_eq_signOf_of hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS haS hat G

/-! ### The charges -/

/-- The bits of the cached point and of the queries (the `b` of `signCostB`). -/
def bitsB (S lo hi : ℚ) (m ℓ lam : ℕ) : ℕ :=
  precKB S lo hi m ℓ lam + Nat.size ((⌈S⌉).toNat) + Nat.size lam + 2

/-- **The charge of the one-time bisection**: the bisection term of `signCostB` (`precKB + 1` Taylor shifts of the
degree-`d` polynomial at `q(d+1)·bitsB` bits). -/
def setupCost (d q : ℕ) (S lo hi : ℚ) (m ℓ lam : ℕ) : ℕ :=
  (precKB S lo hi m ℓ lam + 1) * (d + 2) ^ 2 * (q * (d + 1) * bitsB S lo hi m ℓ lam) ^ 2

/-- **The charge of one cached query**: the evaluation term of `signCostB` (a polynomial of length `≤ ℓ` at the
cached point, `ℓ·bitsB`-bit arithmetic). It also covers the hit test (length and norm of `G`). -/
def evalCostB (S lo hi : ℚ) (m ℓ lam : ℕ) : ℕ :=
  (ℓ + 1) ^ 2 * (ℓ * bitsB S lo hi m ℓ lam) ^ 2

/-- `signCostB` is the one-time bisection plus one evaluation. -/
lemma signCostB_split (d q : ℕ) (S lo hi : ℚ) (m ℓ lam : ℕ) :
    signCostB d q S lo hi m ℓ lam = setupCost d q S lo hi m ℓ lam + evalCostB S lo hi m ℓ lam := rfl

lemma bitsB_mono {S lo hi : ℚ} (m ℓ : ℕ) {lam lam' : ℕ} (hS : 0 ≤ S) (hlh : lo ≤ hi) (h : lam ≤ lam') :
    bitsB S lo hi m ℓ lam ≤ bitsB S lo hi m ℓ lam' := by
  unfold bitsB
  have := precKB_mono m ℓ hS hlh h
  have := Nat.size_le_size h
  omega

lemma evalCostB_mono {S lo hi : ℚ} (m ℓ : ℕ) {lam lam' : ℕ} (hS : 0 ≤ S) (hlh : lo ≤ hi) (h : lam ≤ lam') :
    evalCostB S lo hi m ℓ lam ≤ evalCostB S lo hi m ℓ lam' := by
  unfold evalCostB
  have := bitsB_mono m ℓ hS hlh h
  gcongr

lemma setupCost_mono (d q : ℕ) {S lo hi : ℚ} (m ℓ : ℕ) {lam lam' : ℕ} (hS : 0 ≤ S) (hlh : lo ≤ hi)
    (h : lam ≤ lam') : setupCost d q S lo hi m ℓ lam ≤ setupCost d q S lo hi m ℓ lam' := by
  unfold setupCost
  have := bitsB_mono m ℓ hS hlh h
  have := precKB_mono m ℓ hS hlh h
  gcongr

lemma signCostB_mono_lam (d q : ℕ) {S lo hi : ℚ} (m ℓ : ℕ) {lam lam' : ℕ} (hS : 0 ≤ S) (hlh : lo ≤ hi)
    (h : lam ≤ lam') : signCostB d q S lo hi m ℓ lam ≤ signCostB d q S lo hi m ℓ lam' := by
  rw [signCostB_split, signCostB_split]
  exact Nat.add_le_add (setupCost_mono d q m ℓ hS hlh h) (evalCostB_mono m ℓ hS hlh h)

/-! ### The costed procedures and the cached raw oracle -/

/-- **The one-time setup**: the cached root, charged `setupCost`. -/
def rootCacheC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) : Costed ℚ :=
  ⟨rootCache fch d q S lo hi m ℓ0 lam0, setupCost d q S lo hi m ℓ0 lam0⟩

@[simp] lemma val_rootCacheC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) :
    (rootCacheC fch d q S lo hi m ℓ0 lam0).val = rootCache fch d q S lo hi m ℓ0 lam0 := rfl

@[simp] lemma cost_rootCacheC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) :
    (rootCacheC fch d q S lo hi m ℓ0 lam0).cost = setupCost d q S lo hi m ℓ0 lam0 := rfl

/-- **One cached query**: on a hit the decision at `a₀`, charged `evalCostB ℓ₀ λ₀`; otherwise `signOf`, charged
`signCost` exactly as `Exact.rawOracle` (the hit test reads `G` once, which `signCost`'s evaluation term covers). -/
def signCacheC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) (a0 : ℚ) (G : List ℤ) : Costed SignType :=
  if cacheHit ℓ0 lam0 G then ⟨signAt S m a0 G, evalCostB S lo hi m ℓ0 lam0⟩
  else ⟨signOf fch d q S lo hi m G, signCost d q S lo hi m G⟩

lemma val_signCacheC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) (a0 : ℚ) (G : List ℤ) :
    (signCacheC fch d q S lo hi m ℓ0 lam0 a0 G).val = signCache fch d q S lo hi m ℓ0 lam0 a0 G := by
  unfold signCacheC signCache; split_ifs <;> rfl

lemma cost_signCacheC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) (a0 : ℚ) (G : List ℤ) :
    (signCacheC fch d q S lo hi m ℓ0 lam0 a0 G).cost =
      if cacheHit ℓ0 lam0 G then evalCostB S lo hi m ℓ0 lam0 else signCost d q S lo hi m G := by
  unfold signCacheC; split_ifs <;> rfl

variable (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (ℓ0 lam0 : ℕ) (a0 : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ))
  (rp rm : Fin n) (ε : ℤ) (j : ℕ)

/-- **The cached raw oracle** (cache `(ℓ₀, λ₀, a₀)`), the counterpart of `Exact.rawOracle`. -/
def cacheRaw : Accel.RawO n where
  lin v := signCacheC fch d q S lo hi (q * n - 1) ℓ0 lam0 a0 (Gv Bs rp rm ε q j v)
  quad x y a b := signCacheC fch d q S lo hi (q * n - 1) ℓ0 lam0 a0 (Gquad Bs rp rm ε q j x y a b)

lemma cacheRaw_lin (v : Fin n → ℤ) : (cacheRaw fch d q S lo hi ℓ0 lam0 a0 Bs rp rm ε j).lin v =
    signCacheC fch d q S lo hi (q * n - 1) ℓ0 lam0 a0 (Gv Bs rp rm ε q j v) := rfl

lemma cacheRaw_quad (x y a b : Fin n → ℤ) : (cacheRaw fch d q S lo hi ℓ0 lam0 a0 Bs rp rm ε j).quad x y a b =
    signCacheC fch d q S lo hi (q * n - 1) ℓ0 lam0 a0 (Gquad Bs rp rm ε q j x y a b) := rfl

variable {fch d q S lo hi Bs rp rm ε j}

/-- **The cached oracle answers every linear query as `Exact.rawOracle` does.** -/
theorem cacheRaw_lin_val (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    (v : Fin n → ℤ) :
    ((cacheRaw fch d q S lo hi ℓ0 lam0 (rootCache fch d q S lo hi (q * n - 1) ℓ0 lam0) Bs rp rm ε j).lin v).val =
      ((rawOracle fch d q S lo hi Bs rp rm ε j).lin v).val := by
  rw [cacheRaw_lin, val_signCacheC]
  exact signCache_eq_signOf hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS ℓ0 lam0 _

/-- **The cached oracle answers every quadratic query as `Exact.rawOracle` does.** -/
theorem cacheRaw_quad_val (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    (x y a b : Fin n → ℤ) :
    ((cacheRaw fch d q S lo hi ℓ0 lam0 (rootCache fch d q S lo hi (q * n - 1) ℓ0 lam0) Bs rp rm ε j).quad
      x y a b).val = ((rawOracle fch d q S lo hi Bs rp rm ε j).quad x y a b).val := by
  rw [cacheRaw_quad, val_signCacheC]
  exact signCache_eq_signOf hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS ℓ0 lam0 _

/-! ### Exact oracles along equal answers -/

/-- **An exact oracle transported along equal answers**: a raw oracle answering every query as the exact oracle
`O` is exact for the same functional. Every lemma about `O : Oracle φ` applies to `oracleOfVal O R …`, whose raw
part is `R` (`rfl`). -/
def oracleOfVal {φ : Fin n → ℝ} (O : Accel.Oracle φ) (R : Accel.RawO n)
    (hl : ∀ v, (R.lin v).val = (O.lin v).val) (hq : ∀ x y a b, (R.quad x y a b).val = (O.quad x y a b).val) :
    Accel.Oracle φ where
  toRawO := R
  lin_spec v := (hl v).trans (O.lin_spec v)
  quad_spec x y a b := (hq x y a b).trans (O.quad_spec x y a b)

lemma oracleOfVal_toRawO {φ : Fin n → ℝ} (O : Accel.Oracle φ) (R : Accel.RawO n)
    (hl : ∀ v, (R.lin v).val = (O.lin v).val) (hq : ∀ x y a b, (R.quad x y a b).val = (O.quad x y a b).val) :
    (oracleOfVal O R hl hq).toRawO = R := rfl

/-- **The exact cached oracle for `ψ = psiF Bs rp rm ε q j t`** (the counterpart of `Exact.mkOracle`). -/
noncomputable def mkCacheOracle {t : ℝ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi)
    (hhiS : hi ≤ S) : Accel.Oracle (psiF Bs rp rm ε q j t) :=
  oracleOfVal (mkOracle fch d q S lo hi Bs rp rm ε j hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS)
    (cacheRaw fch d q S lo hi ℓ0 lam0 (rootCache fch d q S lo hi (q * n - 1) ℓ0 lam0) Bs rp rm ε j)
    (cacheRaw_lin_val ℓ0 lam0 hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS)
    (cacheRaw_quad_val ℓ0 lam0 hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS)

/-- The raw part of `mkCacheOracle` is `cacheRaw` at the cached root. -/
lemma mkCacheOracle_toRawO {t : ℝ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi)
    (hhiS : hi ≤ S) :
    (mkCacheOracle ℓ0 lam0 hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS (Bs := Bs) (rp := rp)
      (rm := rm) (ε := ε) (j := j)).toRawO =
      cacheRaw fch d q S lo hi ℓ0 lam0 (rootCache fch d q S lo hi (q * n - 1) ℓ0 lam0) Bs rp rm ε j := rfl

/-! ### The cached oracle of the runner (`σ ψ_j`, bracket `[0, S]`) -/

/-- **The cached raw oracle of `σ ψ_j`** (the counterpart of `DecideW.rawO`), cache `(ℓ₀, λ₀, a₀)`. -/
def rawOC (fch : List ℤ) (S : ℕ) (Bs : List (Mat n)) (ℓ0 lam0 : ℕ) (a0 : ℚ) (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) :
    Accel.RawO n :=
  if sg = 1 then cacheRaw fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 a0 Bs rp rm ε j
  else Accel.RawO.neg (cacheRaw fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 a0 Bs rp rm ε j)

/-- **The cached root of a seed**: `t` to the depth of every query of length `≤ ℓ₀` and norm `≤ λ₀`, bracket
`[0, S]`, `q = qW n`, `d = n` (as `rawO`). -/
def rootS (fch : List ℤ) (n S ℓ0 lam0 : ℕ) : ℚ :=
  rootCache fch n (qW n) (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0

/-- **The one-time setup of a seed**, charged `setupCost`. -/
def rootSC (fch : List ℤ) (n S ℓ0 lam0 : ℕ) : Costed ℚ :=
  rootCacheC fch n (qW n) (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0

@[simp] lemma val_rootSC (fch : List ℤ) (n S ℓ0 lam0 : ℕ) : (rootSC fch n S ℓ0 lam0).val = rootS fch n S ℓ0 lam0 :=
  rfl

/-- **`rawOC` answers every linear query as `rawO`**, under the hypotheses of `Exact.mkOracle`. -/
theorem rawOC_lin_val {fch : List ℤ} {S : ℕ} {Bs : List (Mat n)} (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = n) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ qW n = ρ)
    (c : Mat n) {w : Fin n → ℝ} (hw0 : w ≠ 0) (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w)
    (hS : (1 : ℚ) ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ ((S : ℚ) : ℝ)) (hhi : t < ((S : ℚ) : ℝ))
    (ℓ0 lam0 : ℕ) (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) (v : Vec n) :
    ((rawOC fch S Bs ℓ0 lam0 (rootS fch n S ℓ0 lam0) rp rm sg ε j).lin v).val =
      ((rawO fch S Bs rp rm sg ε j).lin v).val := by
  have hq : 0 < qW n := by unfold qW; omega
  have key := cacheRaw_lin_val ℓ0 lam0 (Bs := Bs) (rp := rp) (rm := rm) (ε := ε) (j := j) hq hmon hdeg hρ hdom
    ht htq c hw0 hw hS hc le_rfl (by simp [ht.le]) hhi le_rfl v
  unfold rawOC rawO rootS
  split_ifs
  · exact key
  · show -(_ : SignType) = -_
    rw [key]

/-- **`rawOC` answers every quadratic query as `rawO`**, under the hypotheses of `Exact.mkOracle`. -/
theorem rawOC_quad_val {fch : List ℤ} {S : ℕ} {Bs : List (Mat n)} (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = n) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ qW n = ρ)
    (c : Mat n) {w : Fin n → ℝ} (hw0 : w ≠ 0) (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w)
    (hS : (1 : ℚ) ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ ((S : ℚ) : ℝ)) (hhi : t < ((S : ℚ) : ℝ))
    (ℓ0 lam0 : ℕ) (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) (x y a b : Vec n) :
    ((rawOC fch S Bs ℓ0 lam0 (rootS fch n S ℓ0 lam0) rp rm sg ε j).quad x y a b).val =
      ((rawO fch S Bs rp rm sg ε j).quad x y a b).val := by
  have hq : 0 < qW n := by unfold qW; omega
  have key := cacheRaw_quad_val ℓ0 lam0 (Bs := Bs) (rp := rp) (rm := rm) (ε := ε) (j := j) hq hmon hdeg hρ hdom
    ht htq c hw0 hw hS hc le_rfl (by simp [ht.le]) hhi le_rfl x y a b
  unfold rawOC rawO rootS
  split_ifs
  · exact key
  · exact key

/-! ### At a seed -/

/-- **The hypotheses of `Exact.mkOracle` at a seed** (`t = ρ^{1/(2n+1)}`, bracket `[0, Sb n β]`), as in
`A_TwoCert.oracle_data`. -/
lemma seed_hyps {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U) (hU : IsUnitri U)
    (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) :
    ∃ t : ℝ, 0 < t ∧ t ^ (2 * n + 1) = sd.ρ ∧ t < (((Sb n β : ℕ) : ℚ) : ℝ) ∧
      (realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).Monic ∧
      (realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).natDegree = n ∧
      (realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))).IsRoot sd.ρ ∧
      (∀ μ : ℂ, aeval μ (realPoly (LinAlg.berk n (reflProd (U + Uᵀ) simple))) = 0 → μ.re ≤ sd.ρ) ∧
      (∃ w : Fin n → ℝ, w ≠ 0 ∧ ((reflProd (U + Uᵀ) simple).map (algebraMap ℤ ℝ)) *ᵥ w = sd.ρ • w) ∧
      (1 : ℚ) ≤ ((Sb n β : ℕ) : ℚ) ∧
      (∀ k, ∑ l, (|(reflProd (U + Uᵀ) simple) k l| : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ)) := by
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  set t : ℝ := sd.ρ ^ ((1 : ℝ) / (2 * n + 1 : ℕ)) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hρ0 _
  have htq : t ^ (2 * n + 1) = sd.ρ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have : (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  set Φ := reflProd (U + Uᵀ) simple with hΦ
  obtain ⟨hmon, hdeg, hroot, hdom, hw, -, -, htS⟩ :=
    seed_oracle_inputs sd hgram hU hcox (q := 2 * n + 1) (by omega) htq
  have hSb1 : (1 : ℚ) ≤ (Sb n β : ℚ) := by
    have : 1 ≤ Sb n β := by unfold Sb; omega
    exact_mod_cast this
  have hrowS := rowS_Phi_le hβ
  have hc : ∀ k, ∑ l, (|Φ k l| : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := fun k => by
    have := rowsum_Phi_le hβ k
    push_cast at this ⊢
    unfold Sb; push_cast; linarith
  have hhi : t < (((Sb n β : ℕ) : ℚ) : ℝ) := by
    have : ((rowS Φ : ℚ) : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := by exact_mod_cast hrowS
    linarith
  exact ⟨t, ht, htq, hhi, hmon, hdeg, hroot, hdom, hw, hSb1, hc⟩

/-- **At a seed, the cached oracle answers every query of every grid point as the exact oracle `rawO`.** -/
theorem rawOC_seed_val {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U)
    (hU : IsUnitri U) (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ}
    (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) (ℓ0 lam0 : ℕ) (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) :
    (∀ v, ((rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
        ℓ0 lam0 (rootS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) rp rm sg ε j).lin v).val =
      ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
        rp rm sg ε j).lin v).val) ∧
    (∀ x y a b, ((rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
        (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ℓ0 lam0
        (rootS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) rp rm sg ε j).quad x y a b).val =
      ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
        rp rm sg ε j).quad x y a b).val) := by
  obtain ⟨t, ht, htq, hhi, hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, hS, hc⟩ := seed_hyps sd hgram hU hcox hβ
  exact ⟨fun v => rawOC_lin_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi ℓ0 lam0 rp rm sg ε j v,
    fun x y a b => rawOC_quad_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi ℓ0 lam0 rp rm sg ε j x y a b⟩

/-- **The exact cached oracles at a seed** (the counterpart of `A_TwoCert.oracle_data` + `exists_oracle`): one `t`
with `t^{2n+1} = ρ`, and for every grid point `(r₊, r₋, sg, ε, j)` with `sg = ±1` an exact oracle of `sg • ψ` whose
raw part is the cached `rawOC` at the seed's cached root. -/
theorem oracle_data_cache {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U)
    (hU : IsUnitri U) (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ}
    (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) (ℓ0 lam0 : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ^ (2 * n + 1) = sd.ρ ∧
      ∀ (rp rm : Fin n) (sg ε : ℤ) (j : ℕ), (sg = 1 ∨ sg = -1) →
        ∃ O : Accel.Oracle ((sg : ℝ) • psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t),
          O.toRawO = rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
            (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ℓ0 lam0
            (rootS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) rp rm sg ε j := by
  obtain ⟨t, ht, htq, hhi, hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, hS, hc⟩ := seed_hyps sd hgram hU hcox hβ
  refine ⟨t, ht, htq, fun rp rm sg ε j hsg => ?_⟩
  have hq : 0 < qW n := by unfold qW; omega
  set O0 := mkOracle (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
    (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j (t := t) hq hmon hdeg hroot hdom ht htq _ hw0 hw hS hc
    le_rfl (by simp [ht.le]) hhi le_rfl
  obtain ⟨O', hO'⟩ := exists_oracle O0 rfl hsg
  refine ⟨oracleOfVal O' _ (fun v => ?_) (fun x y a b => ?_), rfl⟩
  · rw [hO']; exact rawOC_lin_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi ℓ0 lam0 rp rm sg ε j v
  · rw [hO']; exact rawOC_quad_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi ℓ0 lam0 rp rm sg ε j x y a b

end QuiverMutation.E2E.A
