import QuiverMutation.E2E.A_ClosedOracle
import QuiverMutation.E2E.A_CacheRunCost

/-!
# E2E (A6): the charges of the cheap cached oracle

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A6). At the runner's parameters (`V₀ = VN n β`, `ℓ₀ = ellW n`,
`λ₀ = lamV n β V₀`, `X₀ = λ₀ S^{ℓ₀}`, `m = qW n · n − 1`):

* the rounding precision `apxP n β = size (24 n V₀ (2X₀ + 1) X₀^m)` (`apxP_spec`: the precision hypothesis of
  `A_ClosedOracle`), `≤ 250 Z⁹` (`PH.apxPC`);
* **the charge of one query** `CoAN n β = 16 (ℓ₀+1)² (size λ₀ + 3)² + (8n + 2 size m + 2 size ℓ₀ + 16)(2 bA)²`, where
  `bA` bounds the bits of every number of a query (`bA = P + size X₀ + size V₀ + size n + 8`): building the query
  polynomial (`≤ 16 (ℓ₀+1)²` products of entries of `≤ size λ₀ + 2` bits, polynomial products for the quadratic
  queries), `≤ 4n` products and sums for the approximate values, three products, `X^m` and `S^{len}` by repeated
  squaring, the dead-zone comparison; **`PH.CoANC`: `CoAN ≤ 9·10⁶ Z¹⁹`** (the cached charge of (A5) was
  `CoEN ≤ 331822656 Z²⁶`);
* the point `rootAN` (one bisection step more than `rootN`; `setupA ≤ 8 CoSN`, `PH.setupAC`) and the basis values of
  one run (`cBasN`: `n` evaluations at the point and roundings, `PH.cBasC ≤ Z³⁹`);
* `rawOAN fch Bs β a cv ch`: the runner's cheap oracle; `cost_rawOAN_lin`, `cost_rawOAN_quad`: every query on
  `Small (VN n β)` costs `CoAN n β`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac DecideW Accel Affine Costed Exact

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Parameters -/

/-- `X₀ = λ₀ S^{ℓ₀}`, the bound of `‖G‖₁ S^{len G}` over the hits. -/
def X0N (n β : ℕ) : ℕ := lamV n β (VN n β) * Sb n β ^ ellW n

/-- **The rounding precision** of the runner's cheap oracle. -/
def apxP (n β : ℕ) : ℕ :=
  Nat.size (24 * n * VN n β * (2 * X0N n β + 1) * X0N n β ^ (qW n * n - 1))

/-- The precision hypothesis of `A_ClosedOracle` holds for `apxP`. -/
lemma apxP_spec (n β : ℕ) :
    24 * (n : ℚ) * (VN n β : ℕ) * (2 * ((lamV n β (VN n β) : ℕ) * ((Sb n β : ℕ) : ℚ) ^ ellW n) + 1) *
      ((lamV n β (VN n β) : ℕ) * ((Sb n β : ℕ) : ℚ) ^ ellW n) ^ (qW n * n - 1) ≤ 2 ^ apxP n β := by
  have h := Nat.lt_size_self (24 * n * VN n β * (2 * X0N n β + 1) * X0N n β ^ (qW n * n - 1))
  have h' : ((24 * n * VN n β * (2 * X0N n β + 1) * X0N n β ^ (qW n * n - 1) : ℕ) : ℚ) ≤
      ((2 ^ apxP n β : ℕ) : ℚ) := by exact_mod_cast h.le
  unfold X0N at h'
  push_cast at h'
  exact h'

/-- The bits of every number of a query. -/
def bA (n β : ℕ) : ℕ := apxP n β + Nat.size (X0N n β) + Nat.size (VN n β) + Nat.size n + 8

/-- **The charge of one query of the cheap oracle.** -/
def CoAN (n β : ℕ) : ℕ :=
  16 * (ellW n + 1) ^ 2 * (Nat.size (lamV n β (VN n β)) + 3) ^ 2 +
    (8 * n + 2 * Nat.size (qW n * n - 1) + 2 * Nat.size (ellW n) + 16) * (2 * bA n β) ^ 2

/-! ### The point and the basis values -/

/-- The charge of `precKB + 1` bisection steps (`setupCost` with one more step and one more bit). -/
def setupCost1 (d q : ℕ) (S lo hi : ℚ) (m ℓ lam : ℕ) : ℕ :=
  (precKB S lo hi m ℓ lam + 2) * (d + 2) ^ 2 * (q * (d + 1) * (bitsB S lo hi m ℓ lam + 1)) ^ 2

/-- The one-time charge of the point `rootAN`. -/
def setupA (n β : ℕ) : ℕ :=
  setupCost1 n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β (VN n β))

/-- **The point of the runner's cheap oracle** (one bisection step finer than `rootN`). -/
def rootAN (fch : List ℤ) (n β : ℕ) : Costed ℚ :=
  ⟨rootAS fch n (Sb n β) (ellW n) (lamV n β (VN n β)), setupA n β⟩

@[simp] lemma val_rootAN (fch : List ℤ) (n β : ℕ) :
    (rootAN fch n β).val = rootAS fch n (Sb n β) (ellW n) (lamV n β (VN n β)) := rfl

lemma cost_rootAN (fch : List ℤ) (n β : ℕ) : (rootAN fch n β).cost = setupA n β := rfl

/-- The bits of the points (`bitsB` at the runner's parameters). -/
def bitsBN (n β : ℕ) : ℕ :=
  bitsB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β (VN n β))

/-- **The basis values of one run**: `n` evaluations of a polynomial of length `≤ ℓ₀` at the point (Horner, numbers of
`≤ ℓ₀ (bitsB + 1)` bits) and their roundings to `P` bits. -/
def cBasN (n β : ℕ) : ℕ :=
  n * (2 * (ellW n + 1) ^ 2 * (ellW n * (bitsBN n β + 1) + apxP n β + 1) ^ 2)

/-- **The runner's cheap oracle** at the grid point `ch`, point `a`. -/
def rawOAN (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a : ℚ) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : RawO n :=
  rawOA fch (Sb n β) Bs (ellW n) (lamV n β (VN n β)) (VN n β) (CoAN n β)
    (bvecS Bs ch.1 ch.2.1 ch.2.2.2.1 ch.2.2.2.2 a (apxP n β)) ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2

/-! ### Per-query costs -/

section Oracle

variable {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) {rp rm : Fin n} {sg ε : ℤ} {j : ℕ}
  (hε : |ε| ≤ 1) (hj : j ≤ 2 * n)

include hU hε hj in
/-- **A linear query on `Small (VN n β)` costs `CoAN n β`.** -/
theorem cost_rawOA_lin (cv : Fin n → ℚ) (v : Vec n) (hv : Small (VN n β) v) :
    ((rawOA (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellW n) (lamV n β (VN n β)) (VN n β) (CoAN n β) cv rp rm sg ε j).lin v).cost = CoAN n β := by
  have hh : hitL (ellW n) (lamV n β (VN n β)) (VN n β) v
      (Gv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j v) := ⟨hv, hit_Gv hU hε hj hv⟩
  have key : ((apxRaw (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (ellW n)
      (lamV n β (VN n β)) (VN n β) (CoAN n β) cv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j).lin
        v).cost = CoAN n β := by
    show (if _ then _ else _ : Costed SignType).cost = _
    rw [if_pos hh]
  unfold rawOA
  by_cases hsg : sg = 1
  · rw [if_pos hsg]; exact key
  · rw [if_neg hsg]; exact key

include hU hε hj in
/-- **A quadratic query on `Small (VN n β)` costs `CoAN n β`.** -/
theorem cost_rawOA_quad (cv : Fin n → ℚ) (x y a b : Vec n) (hx : Small (VN n β) x) (hy : Small (VN n β) y)
    (ha : Small (VN n β) a) (hb : Small (VN n β) b) :
    ((rawOA (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellW n) (lamV n β (VN n β)) (VN n β) (CoAN n β) cv rp rm sg ε j).quad x y a b).cost = CoAN n β := by
  have hh : hitQ (ellW n) (lamV n β (VN n β)) (VN n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n)
      j x y a b := ⟨⟨hx, hit_Gv hU hε hj hx⟩, ⟨hy, hit_Gv hU hε hj hy⟩, ⟨ha, hit_Gv hU hε hj ha⟩,
        ⟨hb, hit_Gv hU hε hj hb⟩, hit_Gquad hU hε hj hx hy ha hb⟩
  have key : ((apxRaw (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (ellW n)
      (lamV n β (VN n β)) (VN n β) (CoAN n β) cv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j).quad
        x y a b).cost = CoAN n β := by
    show (if _ then _ else _ : Costed SignType).cost = _
    rw [if_pos hh]
  unfold rawOA
  by_cases hsg : sg = 1
  · rw [if_pos hsg]; exact key
  · rw [if_neg hsg]; exact key

end Oracle

/-- **The runner's cheap oracle on `Small (VN n β)`**: every linear and quadratic query costs `CoAN n β`, for every
grid point and every point. -/
theorem cost_rawOAN {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) {ch : Fin n × Fin n × ℤ × ℤ × ℕ}
    (hch : ch ∈ choices n) (a : ℚ) :
    (∀ v : Vec n, Small (VN n β) v →
      ((rawOAN (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a
        ch).lin v).cost = CoAN n β) ∧
    (∀ x y a' b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a' → Small (VN n β) b →
      ((rawOAN (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β a
        ch).quad x y a' b).cost = CoAN n β) := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  exact ⟨fun v hv => cost_rawOA_lin hU hε' hj _ v hv,
    fun x y a' b hx hy ha hb => cost_rawOA_quad hU hε' hj _ x y a' b hx hy ha hb⟩

/-! ### Bit sizes -/

lemma precKB_nat (S m ℓ lam : ℕ) :
    precKB (S : ℚ) 0 (S : ℚ) m ℓ lam = Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 := by
  have e1 : ((S : ℚ) - 0) * 4 * (ℓ : ℚ) * ((lam : ℚ) * (S : ℚ) ^ ℓ * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m) =
      ((S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) : ℕ) : ℚ) := by push_cast; ring
  unfold precKB
  rw [e1, Int.ceil_natCast, Int.toNat_natCast]

lemma bitsB_nat (S m ℓ lam : ℕ) :
    bitsB (S : ℚ) 0 (S : ℚ) m ℓ lam = Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 +
      Nat.size S + Nat.size lam + 2 := by
  have e2 : (⌈(S : ℚ)⌉).toNat = S := by rw [Int.ceil_natCast, Int.toNat_natCast]
  unfold bitsB
  rw [precKB_nat, e2]

section Bounds

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- **The bit calculus of the runner's parameters** (as in `PH.CoENC`): `X₀ < 2^{ku}` with `ku ≤ 124 Z⁷` and
`ku (m+1) ≤ 248 Z⁹`, `size λ₀ ≤ 123 Z⁷`, `precKB ≤ 250 Z⁹`, `bitsB ≤ 253 Z⁹`. -/
lemma PH.bitsC : ∃ ku : ℕ, X0N n β < 2 ^ ku ∧ ku ≤ 124 * Z ^ 7 ∧ ku * (qW n * n - 1 + 1) ≤ 248 * Z ^ 9 ∧
    precKB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β (VN n β)) ≤ 250 * Z ^ 9 ∧
    bitsBN n β ≤ 253 * Z ^ 9 := by
  have hsV := h.sVNC
  have hkS' := h.kS
  have hkB' := h.kbB
  have hl := h.ell
  have hm := h.m1
  have hnZ := h.nZ
  have hZ6 := h.Z6
  unfold X0N bitsBN lamV
  rw [precKB_nat, bitsB_nat]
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
  refine ⟨ku, hu, hku', hkum, by omega, by omega⟩

/-- The rounding precision: `apxP ≤ 250 Z⁹`. -/
lemma PH.apxPC : apxP n β ≤ 250 * Z ^ 9 := by
  obtain ⟨ku, hu, hku, hkum, -, -⟩ := h.bitsC
  have hsV := h.sVNC
  have hnZ := h.nZ
  have hZ6 := h.Z6
  have hV : VN n β < 2 ^ Nat.size (VN n β) := Nat.lt_size_self _
  have h24 : (24 : ℕ) < 2 ^ 5 := by norm_num
  have hX2 : 2 * X0N n β + 1 < 2 ^ (ku + 2) := by
    rw [pow_succ, pow_succ]; omega
  have hXm := t2_pow (qW n * n - 1) hu
  have hall : 24 * n * VN n β * (2 * X0N n β + 1) * X0N n β ^ (qW n * n - 1) <
      2 ^ (5 + n + Nat.size (VN n β) + (ku + 2) + (ku * (qW n * n - 1) + 1)) :=
    t2_mul (t2_mul (t2_mul (t2_mul h24 (t2_self n)) hV) hX2) hXm
  unfold apxP
  refine (size_le_t2 hall).trans ?_
  have e : 5 + n + Nat.size (VN n β) + (ku + 2) + (ku * (qW n * n - 1) + 1) =
      ku * (qW n * n - 1 + 1) + n + Nat.size (VN n β) + 8 := by ring
  rw [e]
  have f1 : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have f2 : 1679616 * Z ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 1) (k := 9) (by norm_num)
  have f3 : 10077696 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 0) (k := 9) (by norm_num)
  omega

/-- The bits of a query: `bA ≤ 256 Z⁹`. -/
lemma PH.bAC : bA n β ≤ 256 * Z ^ 9 := by
  obtain ⟨ku, hu, hku, -, -, -⟩ := h.bitsC
  have hP := h.apxPC
  have hsV := h.sVNC
  have hnZ := h.nZ
  have hZ6 := h.Z6
  have hsX := size_le_t2 hu
  have hsn : Nat.size n ≤ n := size_le_t2 (t2_self n)
  have f1 : 36 * Z ^ 7 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 7) (k := 9) (by norm_num)
  have f2 : 1679616 * Z ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 1) (k := 9) (by norm_num)
  have f3 : 10077696 ≤ Z ^ 9 := by simpa using pw6 hZ6 (i := 0) (k := 9) (by norm_num)
  unfold bA
  omega

/-- **The charge of one query of the cheap oracle**: `CoAN ≤ 9·10⁶ Z¹⁹`. -/
theorem PH.CoANC : CoAN n β ≤ 9 * 10 ^ 6 * Z ^ 19 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hl := h.ell
  have hbA := h.bAC
  have hsl := h.sLamC
  have hsZ : Nat.size Z ≤ Z := size_le_t2 (t2_self Z)
  have hm : qW n * n - 1 < 2 ^ (1 + Nat.size Z + Nat.size Z) := by
    have h1 : qW n * n - 1 + 1 ≤ 2 * Z ^ 2 := h.m1
    have h2 : Z < 2 ^ Nat.size Z := Nat.lt_size_self Z
    have h3 : Z * Z < 2 ^ Nat.size Z * 2 ^ Nat.size Z := Nat.mul_lt_mul'' h2 h2
    have h4 : (2 : ℕ) ^ (1 + Nat.size Z + Nat.size Z) = 2 * (2 ^ Nat.size Z * 2 ^ Nat.size Z) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [h4]
    have : Z ^ 2 = Z * Z := sq Z
    omega
  have hsm : Nat.size (qW n * n - 1) ≤ 2 * Z + 1 := by
    have := size_le_t2 hm; omega
  have hlw : ellW n < 2 ^ (3 + Nat.size Z + Nat.size Z) := by
    have h2 : Z < 2 ^ Nat.size Z := Nat.lt_size_self Z
    have h3 : Z * Z < 2 ^ Nat.size Z * 2 ^ Nat.size Z := Nat.mul_lt_mul'' h2 h2
    rw [pow_add, pow_add]
    have : Z ^ 2 = Z * Z := sq Z
    have : (2 : ℕ) ^ 3 = 8 := by norm_num
    nlinarith
  have hsw : Nat.size (ellW n) ≤ 2 * Z + 3 := by
    have := size_le_t2 hlw; omega
  have hfac : 8 * n + 2 * Nat.size (qW n * n - 1) + 2 * Nat.size (ellW n) + 16 ≤ 20 * Z := by omega
  have T1 : 16 * (ellW n + 1) ^ 2 * (Nat.size (lamV n β (VN n β)) + 3) ^ 2 ≤ 16 * 81 * 15376 * Z ^ 18 := by
    have a1 : ellW n + 1 ≤ 9 * Z ^ 2 := by
      have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have a2 : Nat.size (lamV n β (VN n β)) + 3 ≤ 124 * Z ^ 7 := by
      have : 3 ≤ Z ^ 7 := by
        have := pw6 hZ6 (i := 0) (k := 7) (by norm_num); simp at this; omega
      omega
    calc 16 * (ellW n + 1) ^ 2 * (Nat.size (lamV n β (VN n β)) + 3) ^ 2 ≤
        16 * (9 * Z ^ 2) ^ 2 * (124 * Z ^ 7) ^ 2 := by gcongr
      _ = 16 * 81 * 15376 * Z ^ 18 := by ring
  have T2 : (8 * n + 2 * Nat.size (qW n * n - 1) + 2 * Nat.size (ellW n) + 16) * (2 * bA n β) ^ 2 ≤
      20 * 262144 * Z ^ 19 := by
    calc _ ≤ (20 * Z) * (2 * (256 * Z ^ 9)) ^ 2 := by gcongr
      _ = 20 * 262144 * Z ^ 19 := by ring
  have g : 6 * Z ^ 18 ≤ Z ^ 19 := by simpa using pw6 hZ6 (i := 18) (k := 19) (by norm_num)
  unfold CoAN
  norm_num at T1 T2 ⊢
  omega

/-- The point: `setupA ≤ 8 CoSN ≤ 512088000 Z³³`. -/
theorem PH.setupAC : setupA n β ≤ 512088000 * Z ^ 33 := by
  have h1 : setupA n β ≤ 8 * CoSN n β := by
    unfold setupA CoSN CoS setupCost1 setupCost
    set k := precKB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β (VN n β))
    set b := bitsB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamV n β (VN n β))
    have hb : 1 ≤ b := by
      show 1 ≤ bitsB _ _ _ _ _ _; unfold bitsB; omega
    have e1 : k + 2 ≤ 2 * (k + 1) := by omega
    have e2 : (qW n * (n + 1) * (b + 1)) ^ 2 ≤ 4 * (qW n * (n + 1) * b) ^ 2 := by
      have : qW n * (n + 1) * (b + 1) ≤ 2 * (qW n * (n + 1) * b) := by
        have : b + 1 ≤ 2 * b := by omega
        calc qW n * (n + 1) * (b + 1) ≤ qW n * (n + 1) * (2 * b) := Nat.mul_le_mul_left _ this
          _ = 2 * (qW n * (n + 1) * b) := by ring
      calc (qW n * (n + 1) * (b + 1)) ^ 2 ≤ (2 * (qW n * (n + 1) * b)) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 4 * (qW n * (n + 1) * b) ^ 2 := by ring
    calc (k + 2) * (n + 2) ^ 2 * (qW n * (n + 1) * (b + 1)) ^ 2 ≤
        (2 * (k + 1)) * (n + 2) ^ 2 * (4 * (qW n * (n + 1) * b) ^ 2) := by gcongr
      _ = 8 * ((k + 1) * (n + 2) ^ 2 * (qW n * (n + 1) * b) ^ 2) := by ring
  have h2 := h.CoSNC
  omega

/-- The basis values of one run: `cBasN ≤ Z³⁹`. -/
theorem PH.cBasC : cBasN n β ≤ Z ^ 39 := by
  obtain ⟨-, -, -, -, -, hbits⟩ := h.bitsC
  have hP := h.apxPC
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hl := h.ell
  have a1 : ellW n + 1 ≤ 9 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have a2 : ellW n * (bitsBN n β + 1) + apxP n β + 1 ≤ 2283 * Z ^ 11 := by
    have b1 : ellW n * (bitsBN n β + 1) ≤ (8 * Z ^ 2) * (254 * Z ^ 9) := Nat.mul_le_mul hl (by
      have : 1 ≤ Z ^ 9 := Nat.one_le_pow _ _ (by omega)
      omega)
    have e : (8 * Z ^ 2) * (254 * Z ^ 9) = 2032 * Z ^ 11 := by ring
    have f : 250 * Z ^ 9 + 1 ≤ 251 * Z ^ 11 := by
      have : Z ^ 9 ≤ Z ^ 11 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have : 1 ≤ Z ^ 11 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  unfold cBasN
  calc n * (2 * (ellW n + 1) ^ 2 * (ellW n * (bitsBN n β + 1) + apxP n β + 1) ^ 2) ≤
      Z * (2 * (9 * Z ^ 2) ^ 2 * (2283 * Z ^ 11) ^ 2) := by gcongr
    _ = 844358418 * Z ^ 27 := by ring
    _ ≤ 6 ^ 12 * Z ^ 27 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ Z ^ 39 := pw6 hZ6 (i := 27) (k := 39) (by norm_num)

end Bounds

end QuiverMutation.E2E.A
