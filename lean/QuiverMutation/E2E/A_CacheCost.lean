import QuiverMutation.E2E.A_Cache
import QuiverMutation.E2E.A_SharpC

/-!
# E2E (A5): the cached root approximation, part 1 — the charges

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A3) "Cache the root approximation", and (A5).

The old charge of one query on vectors with entries `≤ V` splits as `CoV = CoS + CoE` (`CoV_split`, `rfl`):
`CoS n β V` is the bisection for `t` (`precKB + 1` Taylor shifts), `CoE n β V` the evaluation of the query
polynomial at the bracket end. The cached oracle pays `CoS` once (`rootV`, `cost_rootV`) and `CoE` per query:

* **`cost_rawOC_lin_hit` / `cost_rawOC_quad_hit`**: with the cache built for `V₀`, every query on vectors with
  entries `≤ V₀` costs exactly `CoE n β V₀` (it is a cache hit: `hit_Gv`, `hit_Gquad`);
* **`cost_rawOC_lin_V` / `cost_rawOC_quad_V`**: every query on vectors with entries `≤ V` costs `≤ CoV n β V` when
  `V ≥ V₀`, i.e. no more than the current per-query bound (`cost_rawO_lin_V`);
* `cost_rawOC_lin_miss` / `cost_rawOC_quad_miss`: a cache miss is charged exactly as by `rawO`;
  `cost_rawOC_lin_le` / `cost_rawOC_quad_le`: every query costs `≤ max (cached charge) (old charge)`.

At the runner's parameters (`V₀ = VN n β`, `CoSN`, `CoEN`, `CoN_split`, `rootN`, `rawON`), with `PH n β Z`:
**`PH.CoENC`**: `CoEN n β ≤ 331822656 Z²⁶` (`≤ Z³⁷`, `PH.CoENpow`), against `CoN n β ≤ 64011000 Z³³`
(`A_SharpC.PH.CoNC`), and `PH.CoSNC`: the one-time setup `CoSN n β ≤ CoN n β ≤ 64011000 Z³³`.
**`cost_rawON_sharp`**: every query of the runner's cached oracle on `Small (VN n β)` costs `≤ 331822656 Z²⁶`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac DecideW Accel Affine Costed Exact

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The charges at the runner's parameters -/

/-- The norm bound `λ` of the query polynomials on vectors with entries `≤ V` (the `λ` of `CoV`). -/
def lamV (n β V : ℕ) : ℕ := 3 * Exact.gW n n V (betaB n β) ^ 2

/-- **The one-time charge of the cache** for the queries on vectors with entries `≤ V`. -/
def CoS (n β V : ℕ) : ℕ :=
  setupCost n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β V)

/-- **The charge of one cached query** on vectors with entries `≤ V`. -/
def CoE (n β V : ℕ) : ℕ :=
  evalCostB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β V)

/-- The old per-query charge is the one-time charge plus one cached query. -/
lemma CoV_split (n β V : ℕ) : CoV n β V = CoS n β V + CoE n β V := rfl

lemma lamV_mono (n β : ℕ) {V V' : ℕ} (h : V ≤ V') : lamV n β V ≤ lamV n β V' := by
  unfold lamV Exact.gW
  gcongr

lemma Sb_nonneg (n β : ℕ) : (0 : ℚ) ≤ (Sb n β : ℚ) := by positivity

lemma CoE_mono (n β : ℕ) {V V' : ℕ} (h : V ≤ V') : CoE n β V ≤ CoE n β V' :=
  evalCostB_mono _ _ (Sb_nonneg n β) (Sb_nonneg n β) (lamV_mono n β h)

lemma CoS_mono (n β : ℕ) {V V' : ℕ} (h : V ≤ V') : CoS n β V ≤ CoS n β V' :=
  setupCost_mono _ _ _ _ (Sb_nonneg n β) (Sb_nonneg n β) (lamV_mono n β h)

lemma CoV_mono (n β : ℕ) {V V' : ℕ} (h : V ≤ V') : CoV n β V ≤ CoV n β V' := by
  rw [CoV_split, CoV_split]
  exact Nat.add_le_add (CoS_mono n β h) (CoE_mono n β h)

/-- The one-time charge of the runner's cache (`V = VN n β`). -/
def CoSN (n β : ℕ) : ℕ := CoS n β (VN n β)

/-- **The charge of one cached query of the runner** (`V = VN n β`). -/
def CoEN (n β : ℕ) : ℕ := CoE n β (VN n β)

lemma CoN_split (n β : ℕ) : CoN n β = CoSN n β + CoEN n β := rfl

/-! ### The setup and the runner's cached oracle -/

/-- **The cache of a seed for the queries on vectors with entries `≤ V`**: `rootSC` at `ℓ₀ = ellW n`,
`λ₀ = lamV n β V`. -/
def rootV (fch : List ℤ) (n β V : ℕ) : Costed ℚ := rootSC fch n (Sb n β) (ellW n) (lamV n β V)

@[simp] lemma val_rootV (fch : List ℤ) (n β V : ℕ) :
    (rootV fch n β V).val = rootS fch n (Sb n β) (ellW n) (lamV n β V) := rfl

/-- **The one-time setup costs `CoS n β V`** (`≤ CoV n β V`, the old charge of a single query). -/
theorem cost_rootV (fch : List ℤ) (n β V : ℕ) : (rootV fch n β V).cost = CoS n β V := rfl

lemma CoS_le_CoV (n β V : ℕ) : CoS n β V ≤ CoV n β V := by rw [CoV_split]; omega

lemma CoE_le_CoV (n β V : ℕ) : CoE n β V ≤ CoV n β V := by rw [CoV_split]; omega

/-- The setup of the runner's cache (`V = VN n β`). -/
def rootN (fch : List ℤ) (n β : ℕ) : Costed ℚ := rootV fch n β (VN n β)

theorem cost_rootN (fch : List ℤ) (n β : ℕ) : (rootN fch n β).cost = CoSN n β := rfl

/-- **The runner's cached oracle** at the grid point `ch`, cached point `a₀` (built for `V = VN n β`). -/
def rawON (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a0 : ℚ) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : RawO n :=
  rawOC fch (Sb n β) Bs (ellW n) (lamV n β (VN n β)) a0 ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2

/-! ### Hits, misses and the charge of one query -/

section Generic

variable (fch : List ℤ) (S : ℕ) (Bs : List (Mat n)) (ℓ0 lam0 : ℕ) (a0 : ℚ) (rp rm : Fin n) (sg ε : ℤ) (j : ℕ)

lemma cost_rawOC_lin_eq (v : Vec n) :
    ((rawOC fch S Bs ℓ0 lam0 a0 rp rm sg ε j).lin v).cost =
      if cacheHit ℓ0 lam0 (Gv Bs rp rm ε (qW n) j v) then evalCostB (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0
      else ((rawO fch S Bs rp rm sg ε j).lin v).cost := by
  have key : ((cacheRaw fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 a0 Bs rp rm ε j).lin v).cost =
      if cacheHit ℓ0 lam0 (Gv Bs rp rm ε (qW n) j v) then evalCostB (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0
      else ((rawO fch S Bs rp rm sg ε j).lin v).cost := by
    rw [cacheRaw_lin, cost_signCacheC]
    unfold rawO
    split_ifs <;> rfl
  unfold rawOC
  by_cases hsg : sg = 1
  · rw [if_pos hsg]; exact key
  · rw [if_neg hsg]; exact key

lemma cost_rawOC_quad_eq (x y a b : Vec n) :
    ((rawOC fch S Bs ℓ0 lam0 a0 rp rm sg ε j).quad x y a b).cost =
      if cacheHit ℓ0 lam0 (Gquad Bs rp rm ε (qW n) j x y a b) then
        evalCostB (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0
      else ((rawO fch S Bs rp rm sg ε j).quad x y a b).cost := by
  have key : ((cacheRaw fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 a0 Bs rp rm ε j).quad x y a b).cost =
      if cacheHit ℓ0 lam0 (Gquad Bs rp rm ε (qW n) j x y a b) then
        evalCostB (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0
      else ((rawO fch S Bs rp rm sg ε j).quad x y a b).cost := by
    rw [cacheRaw_quad, cost_signCacheC]
    unfold rawO
    split_ifs <;> rfl
  unfold rawOC
  by_cases hsg : sg = 1
  · rw [if_pos hsg]; exact key
  · rw [if_neg hsg]; exact key

/-- **A cache miss is charged exactly as by `rawO`** (linear queries). -/
theorem cost_rawOC_lin_miss (v : Vec n) (h : ¬ cacheHit ℓ0 lam0 (Gv Bs rp rm ε (qW n) j v)) :
    ((rawOC fch S Bs ℓ0 lam0 a0 rp rm sg ε j).lin v).cost = ((rawO fch S Bs rp rm sg ε j).lin v).cost := by
  rw [cost_rawOC_lin_eq, if_neg h]

/-- **A cache miss is charged exactly as by `rawO`** (quadratic queries). -/
theorem cost_rawOC_quad_miss (x y a b : Vec n) (h : ¬ cacheHit ℓ0 lam0 (Gquad Bs rp rm ε (qW n) j x y a b)) :
    ((rawOC fch S Bs ℓ0 lam0 a0 rp rm sg ε j).quad x y a b).cost =
      ((rawO fch S Bs rp rm sg ε j).quad x y a b).cost := by
  rw [cost_rawOC_quad_eq, if_neg h]

/-- **Every linear query costs at most the cached charge or its old charge.** -/
theorem cost_rawOC_lin_le (v : Vec n) :
    ((rawOC fch S Bs ℓ0 lam0 a0 rp rm sg ε j).lin v).cost ≤
      max (evalCostB (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0) ((rawO fch S Bs rp rm sg ε j).lin v).cost := by
  rw [cost_rawOC_lin_eq]; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Every quadratic query costs at most the cached charge or its old charge.** -/
theorem cost_rawOC_quad_le (x y a b : Vec n) :
    ((rawOC fch S Bs ℓ0 lam0 a0 rp rm sg ε j).quad x y a b).cost ≤
      max (evalCostB (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0)
        ((rawO fch S Bs rp rm sg ε j).quad x y a b).cost := by
  rw [cost_rawOC_quad_eq]; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

end Generic

section Oracle

variable {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) {rp rm : Fin n} {sg ε : ℤ} {j : ℕ}
  (hε : |ε| ≤ 1) (hj : j ≤ 2 * n)

include hU hε hj in
/-- A linear query on vectors with entries `≤ V₀` is a cache hit for the cache built for `V₀`. -/
lemma hit_Gv {V0 : ℕ} {v : Vec n} (hv : Small V0 v) :
    cacheHit (ellW n) (lamV n β V0) (Gv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j v) := by
  constructor
  · refine (Gv_length _ _ _ _ _ _ _).trans ?_
    rw [length_adjC]
    have := Nsh_le (len := n) (q := qW n) hj
    unfold ellW; omega
  · have h := Gv_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hv
      (fun k r a => abs_adjC_le hU k r a) hε
    rw [length_adjC] at h
    refine h.trans ?_
    unfold lamV
    rcases Nat.eq_zero_or_pos (Exact.gW n n V0 (betaB n β)) with h0 | h0
    · simp [h0]
    · have : (1 : ℤ) ≤ Exact.gW n n V0 (betaB n β) := by exact_mod_cast h0
      push_cast; nlinarith

include hU hε hj in
/-- A quadratic query on vectors with entries `≤ V₀` is a cache hit for the cache built for `V₀`. -/
lemma hit_Gquad {V0 : ℕ} {x y a b : Vec n} (hx : Small V0 x) (hy : Small V0 y) (ha : Small V0 a)
    (hb : Small V0 b) :
    cacheHit (ellW n) (lamV n β V0)
      (Gquad (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j x y a b) := by
  constructor
  · refine (Gquad_length _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [length_adjC]
    have := Nsh_le (len := n) (q := qW n) hj
    unfold ellW; omega
  · have h := Gquad_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hx hy ha hb
      (fun k r a => abs_adjC_le hU k r a) hε
    rw [length_adjC] at h
    unfold lamV
    push_cast; exact h

include hU hε hj in
/-- **A cached linear query costs `CoE n β V₀`**: with the cache built for `V₀`, every linear query on vectors with
entries `≤ V₀` is a hit, whatever the cached point `a₀`. -/
theorem cost_rawOC_lin_hit {V0 : ℕ} (a0 : ℚ) (v : Vec n) (hv : Small V0 v) :
    ((rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellW n) (lamV n β V0) a0 rp rm sg ε j).lin v).cost = CoE n β V0 := by
  rw [cost_rawOC_lin_eq, if_pos (hit_Gv hU hε hj hv)]; rfl

include hU hε hj in
/-- **A cached quadratic query costs `CoE n β V₀`.** -/
theorem cost_rawOC_quad_hit {V0 : ℕ} (a0 : ℚ) (x y a b : Vec n) (hx : Small V0 x) (hy : Small V0 y)
    (ha : Small V0 a) (hb : Small V0 b) :
    ((rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellW n) (lamV n β V0) a0 rp rm sg ε j).quad x y a b).cost = CoE n β V0 := by
  rw [cost_rawOC_quad_eq, if_pos (hit_Gquad hU hε hj hx hy ha hb)]; rfl

include hU hε hj in
/-- **No linear query costs more than the current per-query bound**: on vectors with entries `≤ V`, `V ≥ V₀`, the
cached oracle (built for `V₀`) charges `≤ CoV n β V`, the bound of `rawO` (`cost_rawO_lin_V`). -/
theorem cost_rawOC_lin_V {V0 V : ℕ} (hV : V0 ≤ V) (a0 : ℚ) (v : Vec n) (hv : Small V v) :
    ((rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellW n) (lamV n β V0) a0 rp rm sg ε j).lin v).cost ≤ CoV n β V := by
  rw [cost_rawOC_lin_eq]
  split_ifs
  · exact (CoE_le_CoV n β V0).trans (CoV_mono n β hV)
  · exact cost_rawO_lin_V hU hε hj v hv

include hU hε hj in
/-- **No quadratic query costs more than the current per-query bound** (`V ≥ V₀`). -/
theorem cost_rawOC_quad_V {V0 V : ℕ} (hV : V0 ≤ V) (a0 : ℚ) (x y a b : Vec n) (hx : Small V x) (hy : Small V y)
    (ha : Small V a) (hb : Small V b) :
    ((rawOC (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellW n) (lamV n β V0) a0 rp rm sg ε j).quad x y a b).cost ≤ CoV n β V := by
  rw [cost_rawOC_quad_eq]
  split_ifs
  · exact (CoE_le_CoV n β V0).trans (CoV_mono n β hV)
  · exact cost_rawO_quad_V hU hε hj x y a b hx hy ha hb

end Oracle

/-! ### The cached charge as a power of `Z` -/

lemma evalCostB_nat (S m ℓ lam : ℕ) :
    evalCostB (S : ℚ) 0 (S : ℚ) m ℓ lam =
      (ℓ + 1) ^ 2 * (ℓ * (Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
        Nat.size lam + 2)) ^ 2 := by
  have e1 : ((S : ℚ) - 0) * 4 * (ℓ : ℚ) * ((lam : ℚ) * (S : ℚ) ^ ℓ * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m) =
      ((S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) : ℕ) : ℚ) := by push_cast; ring
  have e2 : (⌈(S : ℚ)⌉).toNat = S := by rw [Int.ceil_natCast, Int.toNat_natCast]
  unfold evalCostB bitsB precKB
  rw [e1, Int.ceil_natCast, Int.toNat_natCast, e2]

section Bounds

variable {n β Z : ℕ} (h : PH n β Z)
include h

/-- **The charge of one cached query of the runner**: `CoEN n β ≤ 331822656 Z²⁶` (the old charge is
`CoN n β ≤ 64011000 Z³³`, `PH.CoNC`). Same bit-size calculus as `PH.CoNC`: `ℓ + 1 ≤ 9 Z²`, `ℓ ≤ 8 Z²`,
`bitsB ≤ 253 Z⁹`. -/
theorem PH.CoENC : CoEN n β ≤ 331822656 * Z ^ 26 := by
  have hsV := h.sVNC
  have hkS' := h.kS
  have hkB' := h.kbB
  have hl := h.ell
  have hm := h.m1
  have hnZ := h.nZ
  have hZ6 := h.Z6
  unfold CoEN CoE lamV
  rw [evalCostB_nat]
  set b := Nat.size β with hb
  set S := Sb n β with hSdef
  set ℓ := ellW n with hℓdef
  set m := qW n * n - 1 with hmdef
  set V := VN n β with hVdef
  set lam := 3 * Exact.gW n n V (betaB n β) ^ 2 with hlamdef
  set kS := n + ((n + (b + 2)) * n + 1) + 1 with hkS
  set kB := ((2 + (n + 1)) + ((n + (b + 2)) * n + 1 + 1)) * n + 1 with hkB
  have hS : S < 2 ^ kS := h.sb
  have hBB : betaB n β < 2 ^ kB := h.betaB_lt
  have hV : V < 2 ^ Nat.size V := Nat.lt_size_self V
  have h2 : (2 : ℕ) < 2 ^ 2 := by norm_num
  have h3 : (3 : ℕ) < 2 ^ 2 := by norm_num
  have h4 : (4 : ℕ) < 2 ^ 3 := by norm_num
  have hg : Exact.gW n n V (betaB n β) < 2 ^ ((2 + n) + (n + Nat.size V + kB)) := by
    unfold Exact.gW
    exact t2_mul (t2_mul h2 (t2_self n)) (t2_mul (t2_mul (t2_self n) hV) hBB)
  set kg := (2 + n) + (n + Nat.size V + kB) with hkg
  have hlam : lam < 2 ^ (2 + (kg * 2 + 1)) := t2_mul h3 (t2_pow 2 hg)
  set kl := 2 + (kg * 2 + 1) with hkl
  have hSl : S ^ ℓ < 2 ^ (kS * ℓ + 1) := t2_pow ℓ hS
  have hu : lam * S ^ ℓ < 2 ^ (kl + (kS * ℓ + 1)) := t2_mul hlam hSl
  set ku := kl + (kS * ℓ + 1) with hku
  have hN : S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m) < 2 ^ (kS + 3 + ℓ + (ku + (ku * m + 1))) :=
    t2_mul (t2_mul (t2_mul hS h4) (t2_self ℓ)) (t2_mul hu (t2_pow m hu))
  have hsN := size_le_t2 hN
  have hsS := size_le_t2 hS
  have hsl := size_le_t2 hlam
  have hkl : kl ≤ 123 * Z ^ 7 := by
    have : kl = 4 * n + 2 * Nat.size V + 2 * kB + 7 := by simp only [hkl, hkg]; ring
    rw [this]
    have f1 : 36 * Z ^ 3 ≤ Z ^ 5 := by simpa using pw6 hZ6 (i := 3) (k := 5) (by norm_num)
    have f2 : 36 * Z ^ 5 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 5) (k := 7) (by norm_num)
    have f3 : 46656 * Z ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 1) (k := 7) (by norm_num)
    have f4 : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
    omega
  have hkSl : kS * ℓ ≤ 16 * Z ^ 4 := by
    calc kS * ℓ ≤ (2 * Z ^ 2) * (8 * Z ^ 2) := Nat.mul_le_mul hkS' hl
      _ = 16 * Z ^ 4 := by ring
  have hku' : ku ≤ 124 * Z ^ 7 := by
    have : ku = kl + kS * ℓ + 1 := by simp only [hku]; ring
    rw [this]
    have f1 : 216 * Z ^ 4 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 4) (k := 7) (by norm_num)
    have f3 : 279936 ≤ Z ^ 7 := by simpa using pw6 hZ6 (i := 0) (k := 7) (by norm_num)
    omega
  have hkum : ku * (m + 1) ≤ 248 * Z ^ 9 := by
    calc ku * (m + 1) ≤ (124 * Z ^ 7) * (2 * Z ^ 2) := Nat.mul_le_mul hku' hm
      _ = 248 * Z ^ 9 := by ring
  have f9a : 1296 * Z ^ 7 ≤ Z ^ 11 := by simpa using pw6 hZ6 (i := 7) (k := 11) (by norm_num)
  have f9c : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have f9d : 1679616 * Z ^ 2 ≤ Z ^ 10 := by simpa using pw6 hZ6 (i := 2) (k := 10) (by norm_num)
  have f9e : 6 * Z ^ 9 ≤ Z ^ 10 := by simpa using pw6 hZ6 (i := 9) (k := 10) (by norm_num)
  have f9f : 10077696 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 0) (k := 9) (by norm_num)
  have f9g : 279936 * Z ^ 2 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 2) (k := 9) (by norm_num)
  have hkN : kS + 3 + ℓ + (ku + (ku * m + 1)) ≤ 249 * Z ^ 9 := by
    have : kS + 3 + ℓ + (ku + (ku * m + 1)) = kS + ℓ + 4 + ku * (m + 1) := by ring
    rw [this]; omega
  have hD : Nat.size (S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S + Nat.size lam + 2 ≤
      253 * Z ^ 9 := by omega
  have hE : ℓ + 1 ≤ 9 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  calc _ ≤ (9 * Z ^ 2) ^ 2 * ((8 * Z ^ 2) * (253 * Z ^ 9)) ^ 2 := by gcongr
    _ = 331822656 * Z ^ 26 := by ring

/-- `CoEN n β ≤ Z³⁷` (`331822656 ≤ 6¹¹`). -/
theorem PH.CoENpow : CoEN n β ≤ Z ^ 37 := by
  have h1 := h.CoENC
  have h2 : 6 ^ 11 * Z ^ 26 ≤ Z ^ 37 := by simpa using pw6 h.Z6 (i := 26) (k := 37) (by norm_num)
  norm_num at h2
  omega

/-- **The one-time setup of the runner's cache**: `CoSN n β ≤ CoN n β ≤ 64011000 Z³³`. -/
theorem PH.CoSNC : CoSN n β ≤ 64011000 * Z ^ 33 := by
  have h1 := h.CoNC
  rw [CoN_split] at h1
  omega

end Bounds

/-- **The runner's cached oracle on `Small (VN n β)`**: every linear and quadratic query costs
`CoEN n β ≤ 331822656 Z²⁶` (the exact oracle `rawO` charges up to `CoN n β ≤ 64011000 Z³³`), for every grid point and
every cached point `a₀`. -/
theorem cost_rawON_sharp {U : Mat n} {β Z : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (h : PH n β Z)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) (a0 : ℚ) :
    (∀ v : Vec n, Small (VN n β) v →
      ((rawON (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a0
        ch).lin v).cost ≤ 331822656 * Z ^ 26) ∧
    (∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a → Small (VN n β) b →
      ((rawON (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a0
        ch).quad x y a b).cost ≤ 331822656 * Z ^ 26) := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  refine ⟨fun v hv => ?_, fun x y a b hx hy ha hb => ?_⟩
  · unfold rawON
    rw [cost_rawOC_lin_hit hU hε' hj a0 v hv]
    exact h.CoENC
  · unfold rawON
    rw [cost_rawOC_quad_hit hU hε' hj a0 x y a b hx hy ha hb]
    exact h.CoENC

end QuiverMutation.E2E.A
