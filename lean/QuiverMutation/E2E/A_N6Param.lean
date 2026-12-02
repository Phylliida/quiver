import QuiverMutation.E2E.A_N6Frame
import QuiverMutation.E2E.A_ClosedCost

/-!
# E2E (A10): the parameters of `decidePolyN6`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). Every bit size of the runner is now derived from the budget of
Theorem X′ (`DX n β = n · 2^{XN n β}`, `XX`, `EX`, `A_N6Frame.lean`) instead of `DW n β = n · BnC n β`:

* the query bound `VX = VJ n (aW β) (EX n β) (XX n β) (DX n β) 1` (as `VN`), the norm bound `lamX = lamV n β VX`, the
  polynomial length `ellB n` (balanced grid), `X₀ = lamX · S^{ellB}`, the rounding precision `apxPX` (`apxPX_spec`), the
  bits of a query `bAX`, the charge of one query **`CoAX`** (the formula of `A_ClosedCost.CoAN`);
* the point `rootAX` (charge `setupAX`), the basis values of one run `cBasX` (two vectors: the grid point and the `λ₊`
  row), the counted fuel `fuelX = NNX + 2`, the parameter steps `cParX`;
* the oracles of a run: `rawOAX` (the balanced cheap oracle of the grid point) and `lamOX` (the same oracle at
  `(r, r, 1, 0, 0)`, i.e. the `λ₊` row); **`lamOX_exact`**: at a seed `lamOX` returns the signs of row `r` of
  `adj(ρI − Φ)`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed Exact

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The query bound of the runner at the budget of Theorem X′. -/
def VX (n β : ℕ) : ℕ := VJ n (aW β) (EX n β) (XX n β) (DX n β) 1

/-- The norm bound of the query polynomials. -/
def lamX (n β : ℕ) : ℕ := lamV n β (VX n β)

/-- `X₀ = λ₀ S^{ℓ₀}`. -/
def X0X (n β : ℕ) : ℕ := lamX n β * Sb n β ^ ellB n

/-- **The rounding precision.** -/
def apxPX (n β : ℕ) : ℕ :=
  Nat.size (24 * n * VX n β * (2 * X0X n β + 1) * X0X n β ^ (qW n * n - 1))

lemma apxPX_spec (n β : ℕ) :
    24 * (n : ℚ) * (VX n β : ℕ) * (2 * ((lamX n β : ℕ) * ((Sb n β : ℕ) : ℚ) ^ ellB n) + 1) *
      ((lamX n β : ℕ) * ((Sb n β : ℕ) : ℚ) ^ ellB n) ^ (qW n * n - 1) ≤ 2 ^ apxPX n β := by
  have h := Nat.lt_size_self (24 * n * VX n β * (2 * X0X n β + 1) * X0X n β ^ (qW n * n - 1))
  have h' : ((24 * n * VX n β * (2 * X0X n β + 1) * X0X n β ^ (qW n * n - 1) : ℕ) : ℚ) ≤
      ((2 ^ apxPX n β : ℕ) : ℚ) := by exact_mod_cast h.le
  unfold X0X at h'
  push_cast at h'
  exact h'

/-- The bits of every number of a query. -/
def bAX (n β : ℕ) : ℕ := apxPX n β + Nat.size (X0X n β) + Nat.size (VX n β) + Nat.size n + 8

/-- **The charge of one query** (the formula of `CoAN` at the parameters of Theorem X′). -/
def CoAX (n β : ℕ) : ℕ :=
  16 * (ellB n + 1) ^ 2 * (Nat.size (lamX n β) + 3) ^ 2 +
    (8 * n + 2 * Nat.size (qW n * n - 1) + 2 * Nat.size (ellB n) + 16) * (2 * bAX n β) ^ 2

/-- The one-time charge of the point. -/
def setupAX (n β : ℕ) : ℕ :=
  setupCost1 n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellB n) (lamX n β)

/-- **The point of the cheap oracle** at the parameters of Theorem X′. -/
def rootAX (fch : List ℤ) (n β : ℕ) : Costed ℚ :=
  ⟨rootAS fch n (Sb n β) (ellB n) (lamX n β), setupAX n β⟩

/-- The bits of the point. -/
def bitsBX (n β : ℕ) : ℕ := bitsB (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellB n) (lamX n β)

/-- **The basis values of one run** (two vectors of `n` values: the grid point and the `λ₊` row). -/
def cBasX (n β : ℕ) : ℕ :=
  2 * (n * (2 * (ellB n + 1) ^ 2 * (ellB n * (bitsBX n β + 1) + apxPX n β + 1) ^ 2))

/-- **The oracle of a run**: the balanced cheap oracle of the grid point `ch` at the point `a`. -/
def rawOAX (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a : ℚ) (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : RawO n :=
  rawOAB fch (Sb n β) Bs (ellB n) (lamX n β) (VX n β) (CoAX n β)
    (bvecSB Bs ch.1 ch.2.1 ch.2.2.2.1 ch.2.2.2.2 a (apxPX n β)) ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2

/-- **The `λ₊` oracle of a run**: the same oracle at `(r, r, 1, 0, 0)` (`ψ_B` with `ε = 0`, `j = 0`). -/
def lamOX (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ) (a : ℚ) (r : Fin n) : RawO n :=
  rawOAB fch (Sb n β) Bs (ellB n) (lamX n β) (VX n β) (CoAX n β) (bvecSB Bs r r 0 0 a (apxPX n β)) r r 1 0 0

/-- The counted fuel (`irreducible_def`: the kernel must not unfold the literal inside `NNX`). -/
irreducible_def fuelX (n β : ℕ) : ℕ := NNX n β + 2

/-- The steps of the parameters: `XN`, `DX`, `XX`, `EX` (a bounded number of products, as `cParamN`), `VX`, `lamX`
(`64` products of numbers of `≤ size lamX` bits), and `apxPX`, `X₀` by repeated squaring (`≤ CoAX`). -/
def cParX (n β s : ℕ) : ℕ := 4 * (n + 1) + 4 * XX n β + 4 * s + 40 + 64 * (Nat.size (lamX n β) + 1) ^ 2 + CoAX n β

/-! ### The `λ₊` oracle is exact at a seed -/

lemma psiB_lam (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) (q : ℕ) (t : ℝ) (k : Fin n) :
    ev (psiB Bs r r 0 q 0 t) (simple k) = ∑ k' ∈ Finset.range Bs.length, ((Bs.getD k' 0) r k : ℝ) * (t ^ q) ^ k' := by
  rw [ev_simple]
  unfold psiB
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [← pow_mul]
  simp

/-- **The `λ₊` oracle is exact**: at a seed, its signs on `e_k` are those of row `r` of `adj(ρI − Φ)`. -/
theorem lamOX_exact {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U) (hU : IsUnitri U)
    (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) (r k : Fin n) :
    ((lamOX (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β
      (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) (ellB n) (lamX n β)) r).lin (simple k)).val =
      SignType.sign (adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r k) := by
  obtain ⟨t, ht, htq, hO⟩ := oracle_data_apxB sd hgram hU hcox hβ (ℓ0 := ellB n) (lam0 := lamX n β)
    (V0 := VX n β) (cq := CoAX n β) (apxPX_spec n β)
  obtain ⟨O, hO'⟩ := hO r r 1 0 0 (Or.inl rfl)
  have e : lamOX (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β
      (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) (ellB n) (lamX n β)) r = O.toRawO := by
    rw [hO']; rfl
  rw [e, O.lin_spec, Int.cast_one, one_smul, psiB_lam, adjugate_scalar_sub_eq]
  have htq' : t ^ qW n = sd.ρ := htq
  rw [htq']

end QuiverMutation.E2E.A
