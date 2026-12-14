import QuiverMutation.DyadicDecide.Yes
import QuiverMutation.E2E.A_RowsDecide

/-!
# Dyadic decision procedure: `ExactOrder(B, order, dominance=False)` with the library oracle (DYAD2)

Python (`mutation_acyclic.py`, `ExactOrder.__init__`, `_spectral(f, dominance=False)`): for the order `o`,
`U = U(B, o)`, `c = -U⁻¹Uᵀ`; the type is `'wild'` iff the characteristic polynomial `f` of `c` has a real root
`> 1`, its largest real root `ρ` is simple (`sign f'(ρ) ≠ 0`), and `q = (λ₊ + λ₋) U⁻¹ (λ₊ + λ₋)ᵀ ≠ 0` at `ρ`;
`λ₊`/`λ₋` are the first rows of `adj(ρI − c)` / `ρ^{n−1} adj(ρ⁻¹I − c)` with a nonzero entry, and `λ₋` is negated
when `q < 0`.

Lean (oracle-based primitives, DECIDE-SPEC §3, approved): `Φ = phiU U = reflProd (U + Uᵀ) simple` (`= c`),
`f = charL U` (Berkowitz), the adjugate coefficients `adjL U`; exact signs at `ρ` by `sgnR U = Sel.sgnAt Φ`
(`Exact.signOf`, exact whenever `U` carries a frame of a connected wild acyclic quiver, `Sel.sgnAt_spec`); the real
root `> 1` is **certified** by a sign change `f(a) < 0 < f(b)`, `1 ≤ a ≤ b`, at the rationals `a = lo − (hi − lo)`,
`b = hi` of the `rootTest` bracket of `ρ` after `kRho U` bisections (`rootCert`). The certificate is sound on every
input (`rootCert_sound`, intermediate value theorem).

`exactOrder B o : Option (EO n)` is `some` iff the type is `'wild'`; `EO` keeps `U`, `U⁻¹`, the rows `r₊`, `r₋` and
the relative sign `ε` of `λ₋`.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-! ### The data of an order -/

/-- The coefficients of `charpoly Φ` (lowest degree first). -/
def charL (U : Mat n) : List ℤ := LinAlg.berk n (phiU U)

/-- The coefficient matrices of `adj(XI − Φ)`. -/
def adjL (U : Mat n) : List (Mat n) := (LinAlg.adjC n (phiU U)).val

/-- The bound `S = 1 + max row sum of |Φ|` for every eigenvalue. -/
def rhoS (U : Mat n) : ℚ := (rowS (phiU U) : ℚ)

/-- The exact sign of `G(ρ)` (library oracle). -/
def sgnR (U : Mat n) (G : List ℤ) : SignType := Sel.sgnAt (phiU U) G

/-- Entry `(r, k)` of `adj(XI − Φ)` (Python `Pp`). -/
def lpPoly (U : Mat n) (r k : Fin n) : List ℤ := Sel.adjEntry (adjL U) r k

/-- Entry `(r, k)` of `X^{n−1} adj(X⁻¹I − Φ)` (Python `Pm`). -/
def lmPoly (U : Mat n) (r k : Fin n) : List ℤ := E2E.A.adjEntryM (adjL U) r k

/-- The derivative of a coefficient list (Python `pderiv`). -/
def derivL (f : List ℤ) : List ℤ :=
  (List.range (f.length - 1)).map fun i => ((i + 1 : ℕ) : ℤ) * f.getD (i + 1) 0

/-- Python `nonzero_row(P)`: the first row with an entry of nonzero sign. -/
def firstRow (U : Mat n) (P : Fin n → Fin n → List ℤ) : Option (Fin n) :=
  (List.finRange n).find? fun r => (List.finRange n).any fun a => sgnR U (P r a) != 0

/-- A finite sum of coefficient lists. -/
def sumF (F : Fin n → List ℤ) : List ℤ := (List.finRange n).foldr (fun j acc => LP.add (F j) acc) []

/-- Python `q = Σ_{j,k} Ui[j][k] ph[j] ph[k]` with `ph = λ₊ + λ₋`. -/
def qPoly (Ui : Mat n) (ph : Fin n → List ℤ) : List ℤ :=
  sumF fun j => sumF fun k => LP.scale (Ui j k) (LP.mul (ph j) (ph k))

/-! ### The certified real root `> 1` -/

/-- The bracket of `ρ` after `k` bisections of `[0, S]` with `rootTest`. -/
def rhoBracket (U : Mat n) (k : ℕ) : ℚ × ℚ := Exact.bisect (Exact.rootTest (charL U) n 1) 0 (rhoS U) k

/-- The precision of the root certificate (from the Liouville bounds for `f'(ρ)` and `ρ − 1` and a Lipschitz
bound for `f'` on `[0, S]`). -/
def kRho (U : Mat n) : ℕ :=
  let S := rhoS U
  let g := derivL (charL U)
  let X1 : ℚ := (Exact.lnorm g : ℚ) * S ^ g.length
  let Lf : ℚ := 1 / X1 ^ (n - 1)
  let L1 : ℚ := 1 / (2 * S ^ 2) ^ (n - 1)
  let C : ℚ := (g.length : ℚ) * X1
  Nat.size ⌈4 * S * C / Lf + 4 * S / L1⌉₊ + 1

/-- **The root certificate**: `f(a) < 0 < f(b)` with `1 ≤ a ≤ b`, `a = lo − (hi − lo)`, `b = hi`. -/
def rootCert (U : Mat n) : Bool :=
  let p := rhoBracket U (kRho U)
  let a := p.1 - (p.2 - p.1)
  decide (1 ≤ a) && decide (a ≤ p.2) && decide (LP.eval a ((charL U).map (Int.cast : ℤ → ℚ)) < 0) &&
    decide (0 < LP.eval p.2 ((charL U).map (Int.cast : ℤ → ℚ)))

lemma eval_map_cast (a : ℚ) (l : List ℤ) :
    LP.eval a (l.map (Int.cast : ℤ → ℚ)) = LP.eval a l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [LP.eval, ih]

lemma eval_realPoly (x : ℝ) (f : List ℤ) : (Exact.realPoly f).eval x = LP.eval x f := by
  rw [LP.eval_eq, Exact.realPoly, Polynomial.eval_map, Polynomial.aeval_def]; rfl

/-- **Soundness of the root certificate**: `charpoly Φ` has a real root `> 1`. -/
theorem rootCert_sound {U : Mat n} (h : rootCert U = true) :
    ∃ r : ℝ, 1 < r ∧ (toReal (phiU U)).charpoly.IsRoot r := by
  simp only [rootCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, hab⟩, hfa⟩, hfb⟩ := h
  set p := rhoBracket U (kRho U)
  set a := p.1 - (p.2 - p.1)
  set F : ℝ → ℝ := fun x => (Exact.realPoly (charL U)).eval x with hF
  have hFa : F a < 0 := by
    simp only [hF, eval_realPoly, ← Exact.eval_cast, ← eval_map_cast]; exact_mod_cast hfa
  have hFb : 0 < F p.2 := by
    simp only [hF, eval_realPoly, ← Exact.eval_cast, ← eval_map_cast]; exact_mod_cast hfb
  have hab' : (a : ℝ) ≤ p.2 := by exact_mod_cast hab
  have hcont : ContinuousOn F (Set.Icc (a : ℝ) p.2) :=
    (Exact.realPoly (charL U)).continuous.continuousOn
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hab' hcont ⟨hFa, hFb⟩
  refine ⟨r, lt_of_le_of_lt (by exact_mod_cast h1) hr.1, ?_⟩
  rw [Polynomial.IsRoot.def, ← realPoly_berk]
  exact hr0

/-! ### `ExactOrder` -/

/-- The data of an order of type `'wild'`. -/
structure EO (n : ℕ) where
  /-- `U = U(B, o)`. -/
  U : Mat n
  /-- `U⁻¹`. -/
  Ui : Mat n
  /-- The row of `λ₊` in `adj(ρI − Φ)`. -/
  rp : Fin n
  /-- The row of `λ₋` in `ρ^{n−1} adj(ρ⁻¹I − Φ)`. -/
  rm : Fin n
  /-- The relative sign of `λ₋` (`-1`: Python negates `lm`). -/
  eps : ℤ

/-- **`ExactOrder(B, o, dominance=False)`**, `some` iff the type is `'wild'`. -/
def exactOrder (B : Mat n) (o : Equiv.Perm (Fin n)) : Option (EO n) :=
  let U := companionAt B o
  let Ui := companionInv (relabel o B)
  if rootCert U = false then none
  else if sgnR U (derivL (charL U)) = 0 then none
  else
    match firstRow U (lpPoly U), firstRow U (lmPoly U) with
    | some rp, some rm =>
      let s := sgnR U (qPoly Ui fun j => LP.add (lpPoly U rp j) (lmPoly U rm j))
      if s = 0 then none else some ⟨U, Ui, rp, rm, if s = SignType.neg then -1 else 1⟩
    | _, _ => none

/-- An order of type `'wild'` has `U = U(B, o)` and a certified real root `> 1`. -/
theorem exactOrder_sound {B : Mat n} {o : Equiv.Perm (Fin n)} {e : EO n} (h : exactOrder B o = some e) :
    e.U = companionAt B o ∧ ∃ r : ℝ, 1 < r ∧ (toReal (phiU e.U)).charpoly.IsRoot r := by
  unfold exactOrder at h
  simp only at h
  split_ifs at h with h1 h2
  split at h
  · rename_i rp rm _ _
    split_ifs at h <;> (cases h; exact ⟨rfl, rootCert_sound (by simpa using h1)⟩)
  · exact absurd h (by simp)

end QuiverMutation.Dyadic
