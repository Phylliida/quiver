import QuiverMutation.DualRoots
import QuiverMutation.NegPattern
import QuiverMutation.LeftEnd
import QuiverMutation.Spectral
import QuiverMutation.ST.Main

/-! Probe for docs/axiom-removal/BLUEPRINT.md: the key new statements elaborate (all `sorry`). -/

namespace QuiverMutation.AxRemProbe

open Matrix

variable {n : ℕ}

/-- `dim I_i = U⁻¹ e_i`. -/
def injClass (B : Mat n) (i : Fin n) : Vec n := companionInv B *ᵥ simple i

/-- class-level `τ_C` on `d`-vectors (`d = -[T]`): `Φ d`, except `-[P_i] ↦ [P_i]`. -/
noncomputable def tauD (B0 : Mat n) (v : Vec n) : Vec n := by
  classical exact if ∃ i, v = -projClass B0 i then -v else coxeter B0 *ᵥ v

/-- class-level `τ_C⁻¹` on `d`-vectors: `Φ⁻¹ d`, except `[P_i] ↦ -[P_i]`. -/
noncomputable def tauInvD (B0 : Mat n) (v : Vec n) : Vec n := by
  classical exact
    if ∃ i, v = projClass B0 i then -v else coxPow (companion_isUnitri B0) (-1) *ᵥ v

/-- (γ) the positive real roots made negative by `Φ⁻¹` are the injective classes. -/
theorem coxeter_inv_nonpos_iff {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {β : Vec n} (hβ : IsRealRoot (cartan B0) β) (hpos : Nonneg β) :
    Nonpos (coxPow (companion_isUnitri B0) (-1) *ᵥ β) ↔ ∃ i, β = injClass B0 i := sorry

/-- (α) red `c`-vectors have nonpositive duals. -/
theorem dvec_nonpos_of_cvec_nonpos {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) (h : Nonpos ((seedOf B0 ks).cvec a)) :
    Nonpos (dvec B0 ks a) := sorry

/-- (β) green `c`-vectors have nonnegative left duals `-Φ d`. -/
theorem neg_coxeter_dvec_nonneg {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) (h : Nonneg ((seedOf B0 ks).cvec a)) :
    Nonneg (-(coxeter B0 *ᵥ dvec B0 ks a)) := sorry

/-- (*) **Lemma D, sign form.** -/
theorem dvec_sign {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) :
    Nonpos (dvec B0 ks a) ∨ ∃ i, dvec B0 ks a = projClass B0 i := sorry

/-- (**) at a source `k`. -/
theorem cvec_eq_simple_of_dvec_eq_projClass {B0 : Mat n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) {k : Fin n} (hk : ∀ i, B0 i k ≤ 0) (ks : List (Fin n)) (a : Fin n)
    (h : dvec B0 ks a = projClass B0 k) : (seedOf B0 ks).cvec a = simple k := sorry

/-- row `k` of `G` at a source: the `hrow` hypothesis of `leftEnd`. -/
theorem gmat_row_signCoherent_source {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {k : Fin n} (hk : ∀ i, B0 i k ≤ 0) (ks : List (Fin n)) :
    (∀ b, 0 ≤ gmat B0 ks k b) ∨ (∀ b, gmat B0 ks k b ≤ 0) := sorry

/-- (TS+) re-rooting by one source round. -/
theorem dvec_srcRound_append {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (ks : List (Fin n)) (a : Fin n) :
    dvec B0 (srcRound n ++ ks) a = tauD B0 (dvec B0 ks a) := sorry

/-- (TS) the reverse round. -/
theorem dvec_revRound_append {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (ks : List (Fin n)) (a : Fin n) :
    dvec B0 ((srcRound n).reverse ++ ks) a = tauInvD B0 (dvec B0 ks a) := sorry

/-- the inputs that exist: ST order and Gram. -/
example {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :=
  seedGram hskew hup ks
example {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :=
  ST.speyerThomas_onlyIf B0 hskew hup (seedOf B0 ks).cvec
example {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) := companion_mul_coxeter hskew hup
example {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :=
  dualBasis_spec hskew hup ks
example {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (k : Fin n) :=
  dvec_isRealRoot hskew hup ks k
#check @leftEnd

end QuiverMutation.AxRemProbe
