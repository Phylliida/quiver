import QuiverMutation.ChainCore
import QuiverMutation.PerronCT
import QuiverMutation.PrefixRoot

/-!
# Archived: the object-level versions of `select`, `signstable` and `chain` (milestone M-A8)

**Not built.** This file lives in `lean/old/`, outside the `QuiverMutation` glob of the lakefile.
It collects the 21 declarations that were removed on 2026-11-20 (axiom-removal milestone M-A8,
`docs/axiom-removal/M-A8-journal.md`) from the surviving files named in the section headers below:
their statements mention a cluster model `C : D.ClusterModel` or objects of the cluster-category
layer (`liftP`, `cT`, `ctOf`, ...). Each has a class-level replacement proved with Lean's standard
axioms only (`*_cls`, `pF_liftD`, `dvec_shift`, `stable_C_plus'`, ...), and none had a user left.
The cluster-category layer itself (`ClusterCat`, `ClusterMut`, `ClusterIndex`, `ClusterRound`,
`ClusterStab`, `PerronCT`, `PrefixRoot`, `FKChain`, `Axioms/FuKeller`, with the axioms
`clusterModel_exists` and `fuKeller_gvec_mutation`) was moved next to this file.

To compile it again, move the files of `lean/old/` back into `lean/QuiverMutation/`
(`Axioms/FuKeller.lean` into `lean/QuiverMutation/Axioms/`). It was checked to compile in that
configuration, against the surviving library, before the move.
-/

namespace QuiverMutation

/-! ## From `SignStable.lean` -/

section FromSignStable

open Matrix Filter Topology

variable {n : ℕ} {B : Mat n}

namespace DerivedModel

variable (D : DerivedModel B)

-- `C` and `i0` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
include D in
/-- **Proposition `signstable`**, with a cluster category `C` for `D` (not used any more: the proof
is `signstable_of_tauShift`). -/
theorem signstable_of_cluster (C : D.ClusterModel) (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (hF : AxisFacts sd) (i0 : Fin n)
    (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B ks').B = relabel π (seedOf B ks).B ∧
      ∀ a, (Nonneg ((seedOf B ks').cvec a) ↔ 0 < ev (qF sd) ((seedOf B ks').cvec a)) :=
  signstable_of_tauShift hskew hup hconn hwild sd hF ks

end DerivedModel

end FromSignStable

/-! ## From `SelectPass.lean` -/

section FromSelectPass

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

-- `D` and `C` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
include D in
/-- **Theorem `select`**, passing implies one-signed, with a cluster category `C` for `D` (not
used any more: the proof is `select_pass_cls`). -/
theorem select_pass (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (hF : AxisFacts sd)
    (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lp : Fin n → ℝ} (hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lp a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B' o) (fun a => g * (if 0 < lp a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lp ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a :=
  select_pass_cls hskew hup hconn hwild sd hF i0 hL hκ hlp hne hg hst hz

end DerivedModel

-- `D` and `C` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**(a), uniqueness, with a cluster category `C` for `D` (not used any more:
the proof is `select_unique_cls`). -/
theorem select_unique {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0) (C : D.ClusterModel)
    (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (hF : AxisFacts sd) (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lp1 lp2 z1 z2 : Fin (m + 1) → ℝ}
    (hlp1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ v = κ1 * (ellP sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlp2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ v = κ2 * (ellP sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ * (lp1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ * (lp2 ⬝ᵥ v))
    (hne1 : ∀ a, lp1 a ≠ 0) (hne2 : ∀ a, lp2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1)
    (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lp1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lp2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lp1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lp2 ⬝ᵥ v) :
    SameOr B' o1 o2 :=
  select_unique_cls hskew hup hconn hwild sd hF i0 hB' hw hL1 hL2 hκ1 hκ2 hlp1 hlp2 heig1 heig2
    hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2

end FromSelectPass

/-! ## From `SelectExists.lean` -/

section FromSelectExists

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- `Φ^{-m} C` at the seeds `srcRep m ++ ks` is eventually constant (with a cluster model; the
class-level version is `stable_C_plus'`, used by `signstable_plus_cls`). -/
theorem stable_C_plus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : ∃ M : ℕ, ∀ m, M ≤ m →
      coxPow (companion_isUnitri B0) (-(m : ℤ)) * (seedOf B0 (srcRep n m ++ ks)).C =
        coxPow (companion_isUnitri B0) (-(M : ℤ)) * (seedOf B0 (srcRep n M ++ ks)).C := by
  have hcase : ∀ i, ∃ (b : ℕ) (v : Vec n), ∀ m, b ≤ m →
      coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ dvec B0 (srcRep n m ++ ks) i = v := by
    intro i
    have hT : ∀ m, (ctOf C.complement (srcRep n m ++ ks)).1 i =
        (D.tauC)^[m] ((ctOf C.complement ks).1 i) := by
      intro m; rw [ctOf_srcRep_append C hskew hup, iter_tauCT_val]
    rcases fd_cases (ctOf_fd C ks i) with ⟨y, hy⟩ | hreg
    · refine ⟨(1 - y.1).toNat, tclass B0 (y.1 - 1) y.2, fun m hm => ?_⟩
      rw [C.lemmaD hskew hup, hT, hy, tauC_iter_cT, cls_cT hskew hup, if_neg (by simp; omega), neg_neg,
        coxPow_mulVec_tclass]
      congr 1; ring
    · refine ⟨0, -D.cls ((ctOf C.complement ks).1 i), fun m _ => ?_⟩
      rw [C.lemmaD hskew hup, hT, (tauC_iter_regular C m hreg).2, mulVec_neg, mulVec_mulVec,
        ← coxPow_natCast_eq' hskew hup, coxPow_mul_coxPow', neg_add_cancel]
      simp [coxPow]
  choose b v hbv using hcase
  exact ⟨Finset.univ.sup b, stable_C_of_dvec hskew hup (fun m => srcRep n m ++ ks)
    (fun m => -(m : ℤ)) _ v
    (fun m hm i => hbv i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm))⟩

end DerivedModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **`λ₊`-sign-stable seeds**, with a cluster model (not used any more: `signstable_plus_cls`). -/
theorem signstable_plus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n)
    (ks : List (Fin n)) : ∃ ks' : List (Fin n), (seedOf B0 ks').B = (seedOf B0 ks).B ∧
      ∀ a, ev (ellP sd) ((seedOf B0 ks').cvec a) ≠ 0 ∧
        (Nonneg ((seedOf B0 ks').cvec a) ↔ 0 < ev (ellP sd) ((seedOf B0 ks').cvec a)) :=
  signstable_plus_cls hskew hup hconn hwild sd i0 ks

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**, existence, with a cluster model (not used any more:
`select_exists_cls`). -/
theorem select_exists (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) :=
  select_exists_cls hskew hup hconn hwild sd i0 hks

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- `select_exists`, with the passing order in `Λ(B')`, with a cluster model (not used any more:
`select_exists_lambda_cls`). -/
theorem select_exists_lambda (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) :=
  select_exists_lambda_cls hskew hup hconn hwild sd i0 hks

end DerivedModel

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Corollary `perronNO`**, with a cluster model (not used any more: `perronNO_cls`). -/
theorem perronNO {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0) (C : D.ClusterModel)
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (i0 : Fin (m + 1)) (hB' : IsSkew B') {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0) {z0 : Fin (m + 1) → ℝ}
    (hz0 : IsPerronVec B' o0 sd.ρ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) :=
  perronNO_cls hskew hup hconn hwild sd i0 hB' hks ho0 hz0 hz0ne

end FromSelectExists

/-! ## From `SelectMinus.lean` -/

section FromSelectMinus

open Matrix Filter Topology

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
include D in
/-- **Theorem `select`**, `λ₋` side, passing implies one-signed, with a cluster category `C` for `D`
(not used any more: the proof is `select_pass_minus_cls`). -/
theorem select_pass_minus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lm : Fin n → ℝ}
    (hlm : ∀ v : Fin n → ℝ, lm ⬝ᵥ v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lm a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B' o) (fun a => g * (if 0 < lm a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lm ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a :=
  select_pass_minus_cls hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hL hκ hlm
    hne hg hst hz

end DerivedModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

-- `C` and `i0` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**, `λ₋` side, existence, with a cluster model (not used any more:
`select_exists_minus_cls`). -/
theorem select_exists_minus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) :=
  select_exists_minus_cls hskew hup hconn hwild sd hks

end DerivedModel

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**(a), `λ₋` side, uniqueness, with a cluster category `C` for `D` (not used
any more: the proof is `select_unique_minus_cls`). -/
theorem select_unique_minus {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0)
    (C : D.ClusterModel) (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lm1 lm2 z1 z2 : Fin (m + 1) → ℝ}
    (hlm1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ v = κ1 * (ellM sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlm2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ v = κ2 * (ellM sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm2 ⬝ᵥ v))
    (hne1 : ∀ a, lm1 a ≠ 0) (hne2 : ∀ a, lm2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1)
    (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lm1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lm2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lm1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lm2 ⬝ᵥ v) :
    SameOr B' o1 o2 :=
  select_unique_minus_cls hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hB' hw
    hL1 hL2 hκ1 hκ2 hlm1 hlm2 heig1 heig2 hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Corollary `perronNO`**, `λ₋` side, with a cluster model (not used any more:
`perronNO_minus_cls`). -/
theorem perronNO_minus {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0) (C : D.ClusterModel)
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (i0 : Fin (m + 1)) (hB' : IsSkew B') {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0) {z0 : Fin (m + 1) → ℝ}
    (hz0 : IsPerronVec B' o0 sd.ρ⁻¹ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) :=
  perronNO_minus_cls hskew hup hconn hwild sd i0 hB' hks ho0 hz0 hz0ne

end FromSelectMinus

/-! ## From `PrefixFrame.lean` -/

section FromPrefixFrame

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- **Chamber of the slice `Σ_j`.** Let `u` lie in the window of `Σ_j`: every `u(P_b) < u`,
`u(τP_b) < u` exactly for `b < j`, and `u(τ²P_b) > u`. Then every real root with `φ_u > 0` has
nonnegative `Σ_j`-coordinates. -/
theorem prefix_coord_nonneg (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (hF : AxisFacts sd)
    (i0 : Fin n) {j : ℕ}
    (hj : j ≤ n) {u : ℝ} (hu : 0 < u)
    (hsec : ∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0))
    {β : Vec n} (hβ : IsRealRoot (cartan B0) β) (hpos : 0 < ev (phiU sd u) β) (b : Fin n) :
    0 ≤ bil (companion B0) (fun i => dualBasis B0 (srcPrefix n j) i b) β := by
  rw [prefix_coord hskew hup hj]
  have hΦinv : ∀ (m : ℤ) (a : Fin n), coxPow (companion_isUnitri B0) (-1) *ᵥ tclass B0 m a =
      tclass B0 (m - 1) a := fun m a => by rw [coxPow_mulVec_tclass]; ring_nf
  have hmod : ∀ (m : ℤ) (a : Fin n), m ≤ 0 → Nonneg (tclass B0 m a) := fun m a hm => by
    have := D.cls_mod_nonneg _ (D.tobj_isMod (x := (m, a)) hm)
    rwa [D.cls_tobj hskew hup] at this
  have h0 : ∀ a c : Fin n, c < a → tclass B0 0 a c = 0 := fun a c hca => by
    have e : tclass B0 0 a = projClass B0 a := by unfold tclass; simp [coxPow]
    rw [e]
    simp only [projClass, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact companionInv_lower B0 hca
  have h1 : ∀ a c : Fin n, a < c → tclass B0 1 a c = 0 := fun a c hac => by
    have : tclass B0 1 a = coxeter B0 *ᵥ projClass B0 a := by
      simp only [tclass]; rw [coxPow_one_eq hskew hup]
    rw [this, coxeter_projClass hskew hup]
    simp only [Pi.neg_apply, mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_eq_zero]
    exact companionInv_lower B0 hac
  rcases hF.split hskew hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hnn, hT1, hT2, hp, hq⟩ | ⟨-, -, -, hp, hq⟩
  · -- a transjective class below the section
    rw [← D.cls_tobj hskew hup x] at hpos ⊢
    rw [D.ev_phiU_tobj hskew hup] at hpos
    have hux : D.uT sd x < u := by nlinarith [D.qv_tobj_pos sd hskew hup x]
    have hx := (hsec x).1 hux
    rw [D.cls_tobj hskew hup]
    split_ifs with hb
    · rw [hΦinv]; exact hmod _ _ (by split_ifs at hx <;> omega) b
    · by_cases hx0 : x.1 ≤ 0
      · exact hmod _ _ hx0 b
      · have hx1 : x.1 = 1 := by split_ifs at hx <;> omega
        have hx2 : (x.2 : ℕ) < j := by by_contra hc; rw [if_neg hc] at hx; omega
        have hlt : x.2 < b := Fin.lt_def.2 (by omega)
        have : x = (1, x.2) := Prod.ext hx1 rfl
        rw [this, h1 _ _ hlt]
  · -- minus a transjective class above the section
    rw [← D.cls_tobj hskew hup x] at hpos ⊢
    rw [ev_neg, D.ev_phiU_tobj hskew hup] at hpos
    have hux : u < D.uT sd x := by nlinarith [D.qv_tobj_pos sd hskew hup x]
    have hx : ¬ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0) := fun h => by
      have := (hsec x).2 h; linarith
    push Not at hx
    rw [D.cls_tobj hskew hup]
    split_ifs with hb
    · rw [mulVec_neg, hΦinv, Pi.neg_apply, neg_nonneg]
      by_cases hx2 : 2 ≤ x.1
      · exact D.tclass_nonpos hskew hup (by omega) x.2 b
      · have hx1 : x.1 = 1 := by split_ifs at hx <;> omega
        have hxj : ¬ (x.2 : ℕ) < j := by intro h; rw [if_pos h] at hx; omega
        rw [show x.1 - 1 = 0 by omega, h0 _ _ (Fin.lt_def.2 (by omega))]
    · rw [Pi.neg_apply, neg_nonneg]
      exact D.tclass_nonpos hskew hup (by split_ifs at hx <;> omega) x.2 b
  · -- a real root outside `±T` with `p < 0 < q`: `β ≥ 0` and `Φ⁻¹β ≥ 0`
    split_ifs with hb
    · set γ := coxPow (companion_isUnitri B0) (-1) *ᵥ β
      have hγ : IsRealRoot (cartan B0) γ := by
        have hW : IsW (cartan B0) (coxPow (companion_isUnitri B0) (-1)) := by
          rw [cartan_eq_companion_add hskew hup]; exact isW_coxPow (companion_isUnitri B0) (-1)
        exact hW.isRealRoot hβ
      have hβγ : β = coxPow (companion_isUnitri B0) 1 *ᵥ γ := by
        simp only [γ, mulVec_mulVec, coxPow_mul_coxPow]; simp [coxPow]
      rcases hF.split hskew hγ with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨hγn, -⟩ | ⟨-, -, -, -, hγq⟩
      · exfalso; apply hT1 (x.1 + 1, x.2)
        rw [hβγ, hx, coxPow_mulVec_tclass]; ring_nf
      · exfalso; apply hT2 (x.1 + 1, x.2)
        rw [hβγ, hx, mulVec_neg, coxPow_mulVec_tclass]; ring_nf
      · exact hγn b
      · exfalso
        have := ev_qF_coxPow hskew hup sd (-1) β
        have hρ : 0 < sd.ρ ^ (-(-1 : ℤ)) := by have := sd.one_lt; positivity
        change ev (qF sd) γ = _ at this
        nlinarith
    · exact hnn b
  · -- `q < 0 < p` contradicts `φ_u > 0`
    exfalso
    rw [ev_phiU] at hpos
    nlinarith

end DerivedModel

end FromPrefixFrame

/-! ## From `ChainCore.lean` -/

section FromChainCore

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

/-- **`V_tr` and `r` from a seed.** Let `p` be a path of the pattern of `B⁰` whose exchange matrix is
`B'` up to the relabelling `λ`, with cluster-tilting object `T`. For a normalized pair of Perron
vectors `(z⁺, z⁻)` at an order `o⁺ ∈ Λ(B')` with `z⁺ > 0`: `z⁺_x z⁻_x < 0` exactly when the summand
`T_{lam x}` is transjective, and then `|z⁺_x / z⁻_x| = K u(T_{lam x})` for one constant `K > 0`. The proof
uses the frame of the deep seed `srcRep M ++ p` (cluster-tilting object `τ_C^M T`), whose class is the
one with a positive Perron vector. Statement about objects, not used any more: the class-level
version is `deep_ratio_cls`. -/
theorem deep_ratio (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    {B' : Mat (m + 1)} (hB' : IsSkew B') (p : List (Fin (m + 1))) (lam : Equiv.Perm (Fin (m + 1)))
    (hBlam : B' = relabel lam (seedOf B0 p).B)
    {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op) {Lp : Mat (m + 1)}
    (hLp : IsTransport B0 (companionAt B' op) Lp)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) :
    (∀ x, zp x * zm x < 0 ↔ ∃ y, (ctOf C.complement p).1 (lam x) = D.cT y) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x y, (ctOf C.complement p).1 (lam x) = D.cT y →
      |zp x / zm x| = K * D.uT sd y := by
  set T := ctOf C.complement p with hTdef
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  -- a depth `M` past all transjective summands
  have hMc : ∀ c, ∃ Mc : ℕ, ∀ y, T.1 c = D.cT y → 1 ≤ y.1 + Mc := by
    intro c
    by_cases h : ∃ y, T.1 c = D.cT y
    · obtain ⟨y0, hy0⟩ := h
      refine ⟨(1 - y0.1).toNat, fun y hy => ?_⟩
      have := cT_injective (hy.symm.trans hy0); subst this; omega
    · push Not at h; exact ⟨0, fun y hy => absurd hy (h y)⟩
  choose Mc hMc using hMc
  set M := Finset.univ.sup Mc
  have hM : ∀ c y, T.1 c = D.cT y → 1 ≤ y.1 + M := fun c y hy => by
    have := hMc c y hy; have : Mc c ≤ M := Finset.le_sup (Finset.mem_univ c); omega
  -- the deep seed
  set pM := srcRep (m + 1) M ++ p
  have hTM : ∀ c, (ctOf C.complement pM).1 c = (D.tauC)^[M] (T.1 c) := fun c => by
    rw [ctOf_srcRep_append C hskew hup, iter_tauCT_val]
  have hBM : (seedOf B0 pM).B = (seedOf B0 p).B := by
    rw [seedOf_B, seedOf_B, mutateSeq_append, mutateSeq_srcRep hskew hup]
  -- classes of the deep summands
  have hdv : ∀ c, dvec B0 pM c = -D.cls ((D.tauC)^[M] (T.1 c)) := fun c => by
    rw [C.lemmaD hskew hup, hTM]
  have htr : ∀ c y, T.1 c = D.cT y →
      dvec B0 pM c = D.cls (D.tobj (y.1 + M - 1, y.2)) := by
    intro c y hy
    rw [hdv, hy, tauC_iter_cT]
    have h1 := hM c y hy
    simp only [cT]
    rw [if_neg (by push_cast; omega), D.cls_sh, neg_neg]
  have hreg : ∀ c, D.IsRegular (T.1 c) → D.IsRegular ((D.tauC)^[M] (T.1 c)) := fun c hc =>
    (tauC_iter_regular C M hc).1
  have hperr : ∀ c, D.IsRegular (T.1 c) →
      ev (pF sd) (D.cls ((D.tauC)^[M] (T.1 c))) < 0 ∧ 0 < ev (qF sd) (D.cls ((D.tauC)^[M] (T.1 c))) :=
    fun c hc => by
      have := perron_regular_ct C (axisFacts hskew hup hconn hwild sd) hskew hup pM c
        (by rw [hTM]; exact hreg c hc)
      rwa [hTM] at this
  have hpd : ∀ c, 0 < ev (pF sd) (dvec B0 pM c) := by
    intro c
    rcases fd_cases (T.2.fd c) with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact D.pv_tobj_pos sd hskew hup _
    · rw [hdv, ev_neg, neg_pos]; exact (hperr c hc).1
  -- the seed order of the deep seed and its frame
  obtain ⟨σ, hgram0, -, -, -, -⟩ := seedOrder hskew hup pM
  set LM := colMat fun a => (seedOf B0 pM).cvec (σ a)
  set oM := σ.trans lam.symm
  have hσo : ∀ x, σ (oM.symm x) = lam x := fun x => by simp [oM]
  have hUM : companionAt B' oM = companionAt (seedOf B0 pM).B σ := by
    rw [hBM, hBlam]
    simp only [companionAt, relabel_relabel]
    congr 2; ext a; simp [oM]
  have hgramM : LMᵀ * companion B0 * LM = companionAt B' oM := by
    rw [hUM]; ext a b; rw [transpose_colMat_mul_mul_apply]; exact hgram0 a b
  have hoM : InLambda B' oM := by
    have h := thmP hskew hup pM hgram0
    rw [hBM] at h
    have h' : InLambda (relabel lam.symm B') σ := by
      rw [hBlam, relabel_relabel]; simpa using h
    exact h'.of_relabel
  have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
      wind B' oM w = wind B' op w := fun ℓ w hw => by rw [hoM ℓ w hw, hop ℓ w hw]
  -- the dual basis of the frame
  set Dm := colMat fun a => dvec B0 pM (σ a)
  have hDU : Dmᵀ * companion B0 * LM = 1 := by
    have hspec := dualBasis_spec hskew hup pM
    ext a b
    rw [← bil_entry2]
    show bil (companion B0) (fun i => dualBasis B0 pM i (σ a))
      (fun i => (seedOf B0 pM).C i (σ b)) = _
    rw [bil_entry2, hspec, one_apply, one_apply]
    simp only [σ.injective.eq_iff]
  -- Perron vectors at `oM`
  have hUMu : IsUnitri (companionAt B' oM) := companion_isUnitri _
  obtain ⟨zP, hzP, hPP⟩ := perron_of_frame_plus hskew hup sd hgramM 1
  obtain ⟨zM, hzM, hPM⟩ := perron_of_frame_minus hskew hup sd hgramM (-1)
  have hzPa : ∀ a, zP a = sd.ρ * ev (pF sd) (dvec B0 pM (σ a)) := fun a => by
    rw [zFormula_plus hskew hup sd hUMu hgramM hDU hzP a, colMat_mulVec_simple]; ring
  have hzMa : ∀ a, zM a = -(sd.ρ⁻¹ * ev (qF sd) (dvec B0 pM (σ a))) := fun a => by
    rw [zFormula_minus hskew hup sd hUMu hgramM hDU hzM a, colMat_mulVec_simple]; ring
  set zPv : Fin (m + 1) → ℝ := fun x => zP (oM.symm x)
  set zMv : Fin (m + 1) → ℝ := fun x => zM (oM.symm x)
  have hzPv : ∀ x, zPv x = sd.ρ * ev (pF sd) (dvec B0 pM (lam x)) := fun x => by
    simp only [zPv, hzPa, hσo]
  have hzMv : ∀ x, zMv x = -(sd.ρ⁻¹ * ev (qF sd) (dvec B0 pM (lam x))) := fun x => by
    simp only [zMv, hzMa, hσo]
  have hposP : ∀ x, 0 < zPv x := fun x => by rw [hzPv]; exact mul_pos hρ0 (hpd _)
  -- the class of `oM` is the class of `op`
  have hlineP : ∀ y, IsPerronVec B' op sd.ρ y → ∃ c : ℝ, y = c • zp := fun y hy =>
    perron_line hskew hup sd hLp hy hzp (fun h => by have := hpos i0; rw [h] at this; simp at this)
  have hsame : SameOr B' oM op :=
    perron_unique hB' hw hρ0 hPP hposP hlineP hpos
  have hcompV := compV_congr hsame
  have hPPo : IsPerronVec B' op sd.ρ zPv := by
    intro x; have := hPP x; rwa [hcompV] at this
  have hPMo : IsPerronVec B' op sd.ρ⁻¹ zMv := by
    intro x; have := hPM x; rwa [hcompV] at this
  -- scalars
  obtain ⟨c₁, hc₁⟩ := perron_line hskew hup sd hLp hzp hPPo
    (fun h => by have := hposP i0; rw [h] at this; simp at this)
  have hqd0 : ∀ c, ev (qF sd) (dvec B0 pM c) ≠ 0 := by
    intro c
    rcases fd_cases (T.2.fd c) with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact (D.qv_tobj_pos sd hskew hup _).ne'
    · rw [hdv, ev_neg, neg_ne_zero]
      exact (hperr c hc).2.ne'
  have hzMv0 : zMv ≠ 0 := fun h => by
    have := congrFun h i0
    rw [hzMv] at this
    simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero, inv_eq_zero] at this
    rcases this with h1 | h1
    · linarith
    · exact hqd0 _ h1
  obtain ⟨c₂, hc₂⟩ := perron_line_minus hskew hup sd hLp hzm hPMo hzMv0
  have hc₁pos : 0 < c₁ := by
    have h1 := congrFun hc₁ i0; simp only [Pi.smul_apply, smul_eq_mul] at h1
    have := hpos i0; have := hposP i0
    rw [h1] at *; exact pos_of_mul_pos_left (by linarith) (hposP i0).le
  have hnormM : 0 < chiR (companionAt B' oM) zP zM + chiR (companionAt B' oM) zM zP := by
    rw [norm_pair hskew hup sd hUMu hgramM hzP hzM]
    have := ellP_yp_pos_comb hskew hup hconn hwild sd
    have := sd.one_lt
    nlinarith
  have hc₁₂ : 0 < c₁ * c₂ := by
    unfold NormPV at hnorm
    rw [hcompV.symm] at hnorm
    have e : ∑ x, ∑ y, zp x * (((compV B' oM x y : ℤ) : ℝ) + ((compV B' oM y x : ℤ) : ℝ)) * zm y =
        c₁ * c₂ * (chiR (companionAt B' oM) zP zM + chiR (companionAt B' oM) zM zP) := by
      rw [← normSum_pos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hc₁, hc₂]; simp only [Pi.smul_apply, smul_eq_mul, zPv, zMv]; ring
    rw [e] at hnorm
    exact pos_of_mul_pos_left hnorm hnormM.le
  have hc₂pos : 0 < c₂ := pos_of_mul_pos_right hc₁₂ hc₁pos.le
  -- conclusions
  have hzpx : ∀ x, zp x = c₁ * zPv x := fun x => by
    have := congrFun hc₁ x; simpa using this
  have hzmx : ∀ x, zm x = c₂ * zMv x := fun x => by
    have := congrFun hc₂ x; simpa using this
  refine ⟨fun x => ?_, ⟨c₁ / c₂ * sd.ρ ^ (2 * M), by positivity, fun x y hy => ?_⟩⟩
  · rw [hzpx, hzmx, hzPv, hzMv]
    constructor
    · intro hneg
      rcases fd_cases (T.2.fd (lam x)) with hy | hc
      · exact hy
      · exfalso
        rw [hdv, ev_neg, ev_neg] at hneg
        have h1 := (hperr _ hc).1
        have h2 := (hperr _ hc).2
        have : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
        have h3 : 0 < c₁ * c₂ * sd.ρ * sd.ρ⁻¹ := by positivity
        nlinarith [mul_pos (neg_pos.2 h1) h2]
    · rintro ⟨y, hy⟩
      rw [htr _ y hy]
      have h1 := D.pv_tobj_pos sd hskew hup (y.1 + M - 1, y.2)
      have h2 := D.qv_tobj_pos sd hskew hup (y.1 + M - 1, y.2)
      simp only [pv, qv] at h1 h2
      have : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
      have h3 : 0 < c₁ * c₂ * sd.ρ * sd.ρ⁻¹ := by positivity
      nlinarith [mul_pos h1 h2]
  · rw [hzpx, hzmx, hzPv, hzMv, htr _ y hy]
    set z : ℤ × Fin (m + 1) := (y.1 + M - 1, y.2)
    have h1 := D.pv_tobj_pos sd hskew hup z
    have h2 := D.qv_tobj_pos sd hskew hup z
    simp only [pv, qv] at h1 h2
    set P := ev (pF sd) (D.cls (D.tobj z))
    set Q := ev (qF sd) (D.cls (D.tobj z))
    have hPQ : P / Q = D.uT sd z := rfl
    have hz : D.uT sd z = sd.ρ ^ (2 * ((M : ℤ) - 1)) * D.uT sd y := by
      have := D.uT_shift sd hskew hup y ((M : ℤ) - 1)
      rw [show (y.1 + ((M : ℤ) - 1), y.2) = z from Prod.ext (by simp [z]; ring) rfl] at this
      exact this
    have hρne : sd.ρ ≠ 0 := hρ0.ne'
    have key : c₁ * (sd.ρ * P) / (c₂ * -(sd.ρ⁻¹ * Q)) = -(c₁ / c₂ * sd.ρ ^ 2 * (P / Q)) := by
      field_simp
    rw [key, abs_neg, abs_of_pos (by positivity), hPQ, hz]
    have hpow : sd.ρ ^ 2 * sd.ρ ^ (2 * ((M : ℤ) - 1)) = sd.ρ ^ (2 * M) := by
      rw [← zpow_natCast sd.ρ 2, ← zpow_add₀ hρne, ← zpow_natCast]
      congr 1; push_cast; ring
    rw [← hpow]; ring

end DerivedModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

-- `C` and `i0` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Chamber signs**: in the window of `Σ_j`, a real root is `Σ_j`-positive iff `φ_u > 0`. -/
theorem prefix_sign (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {j : ℕ}
    (hj : j ≤ n) {u : ℝ} (hu : 0 < u)
    (hsec : ∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0))
    {β : Vec n} (hβ : IsRealRoot (cartan B0) β) (hne : ev (phiU sd u) β ≠ 0) :
    Nonneg ((frameP B0 j)⁻¹ *ᵥ β) ↔ 0 < ev (phiU sd u) β := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsec
  exact prefix_sign_cls hskew hup hconn hwild sd hj hu hsec hβ hne

/-- The value of `p` on the lift of a fundamental-domain object to the fundamental domain of `Σ_j`:
positive exactly on the transjective objects of `T_{≥Σ_j}`, negative on regular objects.
Statement about objects, not used any more: the class-level version is `pF_liftD`. -/
lemma pF_liftP (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (j : ℕ) {X : D.Obj} (hX : D.IsFD X)
    (hpreg : D.IsRegular X → ev (pF sd) (D.cls X) < 0) :
    ev (pF sd) (D.cls (D.liftP j X)) ≠ 0 ∧
    ((∃ y, X = D.cT y ∧ (0 < ev (pF sd) (D.cls (D.liftP j X)) ↔
        y.1 ≤ (if (y.2 : ℕ) < j then 1 else 0))) ∨
      (D.IsRegular X ∧ ev (pF sd) (D.cls (D.liftP j X)) < 0)) := by
  rcases fd_cases hX with ⟨y, rfl⟩ | hR
  · have hpos : ∀ z, 0 < ev (pF sd) (D.cls (D.tobj z)) := fun z => D.pv_tobj_pos sd hskew hup z
    by_cases hy0 : y.1 ≤ 0
    · have hcT : D.cT y = D.tobj y := by simp [cT, hy0]
      have hl : D.liftP j (D.cT y) = D.tobj y := by
        rw [hcT]
        exact D.liftP_of_not fun b _ h => sh_ne_mod_of_mod (D.P_mod b) (D.tobj_isMod hy0) h.symm
      rw [hl]
      refine ⟨(hpos y).ne', Or.inl ⟨y, rfl, ⟨fun _ => by split_ifs <;> omega, fun _ => hpos y⟩⟩⟩
    · have hcT : D.cT y = D.sh (D.tobj (y.1 - 1, y.2)) := by simp [cT, hy0]
      by_cases hb : y.1 = 1 ∧ (y.2 : ℕ) < j
      · have hP : D.tobj (y.1 - 1, y.2) = D.P y.2 := by rw [hb.1]; simp [tobj_zero]
        have hl : D.liftP j (D.cT y) = D.tobj (1, y.2) := by
          rw [hcT, hP, D.liftP_shP hb.2]; simp [tobj]
        rw [hl]
        refine ⟨(hpos _).ne', Or.inl ⟨y, rfl, ⟨fun _ => ?_, fun _ => hpos _⟩⟩⟩
        rw [if_pos hb.2]; omega
      · have hl : D.liftP j (D.cT y) = D.cT y := by
          rw [hcT]
          refine D.liftP_of_not fun b hbj h => ?_
          have h' := D.sh.injective h
          have : (y.1 - 1, y.2) = (0, b) := D.tobj_injective (by rw [h', tobj_zero])
          have h1 : y.1 = 1 := by have := congrArg Prod.fst this; simp at this; omega
          have h2 : y.2 = b := congrArg Prod.snd this
          exact hb ⟨h1, h2 ▸ hbj⟩
        rw [hl, hcT, D.cls_sh, ev_neg]
        have := hpos (y.1 - 1, y.2)
        refine ⟨by linarith, Or.inl ⟨y, hcT.symm, ⟨fun h => by linarith, fun h => ?_⟩⟩⟩
        exfalso
        split_ifs at h with hj'
        · exact hb ⟨by omega, hj'⟩
        · omega
  · have hl : D.liftP j X = X :=
      D.liftP_of_not fun b _ h => sh_ne_mod_of_mod (D.P_mod b) hR.1 h.symm
    rw [hl]
    have := hpreg hR
    exact ⟨this.ne, Or.inr ⟨hR, this⟩⟩

/-- **The sign pattern at a root `r_j`.** For an order `o` whose frame consists of the `c`-vectors
(relative to `r_j`) of the seed `q` of the pattern rooted at `r_j` (positions `a ↦` labels `τ a`),
there is a Perron vector for `ρ` at `o` without zero entries, negative exactly where the lift of the
corresponding summand of the cluster-tilting object to the fundamental domain of `Σ_j` has `p > 0`.
Statement about objects, not used any more: the class-level version is `sign_at_prefix_cls`. -/
theorem sign_at_prefix (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {j : ℕ}
    (hj : j ≤ n) (q : List (Fin n)) {B' : Mat n} {o τ : Equiv.Perm (Fin n)}
    (hgram : (colMat fun a i => ((seedOf B0 (srcPrefix n j)).C *
        (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i (τ a))ᵀ * companion B0 *
      colMat (fun a i => ((seedOf B0 (srcPrefix n j)).C *
        (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i (τ a)) = companionAt B' o) :
    ∃ z : Fin n → ℝ, IsPerronVec B' o sd.ρ z ∧ ∀ x, z x ≠ 0 ∧
      (z x < 0 ↔ 0 < ev (pF sd)
        (D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ q)).1 (τ (o.symm x)))))) := by
  set X := (seedOf B0 (srcPrefix n j)).C * (seedOf (seedOf B0 (srcPrefix n j)).B q).C
  set Lv := colMat fun a i => X i (τ a)
  have hU : IsUnitri (companionAt B' o) := companion_isUnitri _
  obtain ⟨zp, hzp, hP⟩ := perron_of_frame_plus hskew hup sd hgram 1
  set Dm := colMat fun a i => Dmat C j q i (τ a)
  have hDU : Dmᵀ * companion B0 * Lv = 1 := by
    have hLD := lemmaD_prefix C hskew hup j hj q
    ext a b
    rw [← bil_entry2]
    show bil (companion B0) (fun i => Dmat C j q i (τ a)) (fun i => X i (τ b)) = _
    rw [bil_entry2, hLD, one_apply, one_apply]
    simp only [τ.injective.eq_iff]
  have hza : ∀ a, zp a = -(sd.ρ * ev (pF sd)
      (D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ q)).1 (τ a))))) := by
    intro a
    rw [zFormula_plus hskew hup sd hU hgram hDU hzp a, colMat_mulVec_simple]
    have : (fun i => Dmat C j q i (τ a)) =
        -D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ q)).1 (τ a))) := by
      funext i; simp [Dmat]
    rw [this, ev_neg]; ring
  refine ⟨fun x => zp (o.symm x), hP, fun x => ?_⟩
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  obtain ⟨hne, -⟩ := pF_liftP hskew hup hconn hwild sd i0 j
    ((ctOf C.complement (srcPrefix n j ++ q)).2.fd (τ (o.symm x)))
    (fun hR => (perron_regular_ct C (axisFacts hskew hup hconn hwild sd) hskew hup _ _ hR).1)
  simp only [hza]
  refine ⟨fun h => hne (by nlinarith [h]), ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc hρ.le]
  · nlinarith [mul_pos hρ h]

end DerivedModel

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `chain`, (⊆)** (model version of `chain_sub_cls`). -/
theorem chain_sub (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hsort : ∀ a b : Fin (m + 1), a ≤ b → D.uT sd (0, a) ≤ D.uT sd (0, b))
    (hwin : ∀ a b : Fin (m + 1), D.uT sd (0, b) < sd.ρ ^ 2 * D.uT sd (0, a))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o)
    (hG : GNon B0 sd B' o) :
    ∃ J, IsInitSeg zp zm J ∧ CutOr B' o op J := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsort hwin
  exact chain_sub_cls hskew hup hconn hwild sd i0 hsort hwin hB' hks hop hzp hzm hpos hnorm ho hG

end DerivedModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- **Shifting a seed by source rounds**, forwards (`a` rounds) and backwards (`b` rounds): the
cluster-tilting object is `τ_C^{a-b}` of the original one, labelwise. -/
lemma shift_ctOf (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (a b : ℕ) (ks : List (Fin n)) (c : Fin n) :
    ((∀ y, (ctOf C.complement ks).1 c = D.cT y →
        (ctOf C.complement (srcRep n a ++ (srcRep n b).reverse ++ ks)).1 c =
          D.cT (y.1 + a - b, y.2)) ∧
      (D.IsRegular ((ctOf C.complement ks).1 c) →
        D.IsRegular ((ctOf C.complement (srcRep n a ++ (srcRep n b).reverse ++ ks)).1 c))) := by
  set T1 := ctOf C.complement ((srcRep n b).reverse ++ ks)
  have hback : (D.tauC)^[b] (T1.1 c) = (ctOf C.complement ks).1 c :=
    iter_ctOf_reroot C hskew hup b ks c
  have hfwd : (ctOf C.complement (srcRep n a ++ (srcRep n b).reverse ++ ks)).1 c =
      (D.tauC)^[a] (T1.1 c) := by
    rw [List.append_assoc, ctOf_srcRep_append C hskew hup, iter_tauCT_val]
  rw [hfwd]
  rcases fd_cases (T1.2.fd c) with ⟨y1, hy1⟩ | hreg
  · rw [hy1, tauC_iter_cT] at hback ⊢
    refine ⟨fun y hy => ?_, fun hR => absurd (hback ▸ hR) (cT_ne_regular _)⟩
    have := cT_injective (hback.trans hy)
    congr 1
    have h1 := congrArg Prod.fst this; have h2 := congrArg Prod.snd this
    simp only at h1 h2
    exact Prod.ext (by simp only; omega) h2
  · refine ⟨fun y hy => ?_, fun _ => (tauC_iter_regular C a hreg).1⟩
    exfalso
    have := (tauC_iter_regular C b hreg).1
    rw [hback, hy] at this
    exact cT_ne_regular _ this

end DerivedModel

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `chain`, (⊇)** (model version of `chain_sup_cls`). -/
theorem chain_sup (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hsort : ∀ a b : Fin (m + 1), a ≤ b → D.uT sd (0, a) ≤ D.uT sd (0, b))
    (hwin : ∀ a b : Fin (m + 1), D.uT sd (0, b) < sd.ρ ^ 2 * D.uT sd (0, a))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) {J : Set (Fin (m + 1))} (hJ : IsInitSeg zp zm J) :
    ∃ o, InLambda B' o ∧ GNon B0 sd B' o ∧ CutOr B' o op J := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsort hwin
  exact chain_sup_cls hskew hup hconn hwild sd i0 hsort hwin hB' hks hop hzp hzm hpos hnorm hJ

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `chain`, `O⁻`** (model version of `chain_minus_cls`). -/
theorem chain_minus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hpos : ∀ x, 0 < zp x)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hzm0 : zm ≠ 0) :
    ∃ (om : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' om ∧
      IsTransport B0 (companionAt B' om) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' om) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      CutOr B' om op {x | zp x * zm x < 0} :=
  chain_minus_cls hskew hup hconn hwild sd i0 hB' hks hop hpos hzm hzm0

end DerivedModel

end FromChainCore

end QuiverMutation
