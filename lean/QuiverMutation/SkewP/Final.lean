import QuiverMutation.SkewP.UnitS

/-!
# M3 headline theorems, unconditional (SKEWP)

The statements with suffix `_st` take `STAllS`, the "only if" half of Speyer–Thomas [ST, Thm 1.4] for
skew-symmetrizable matrices (D. Speyer, H. Thomas, *Acyclic cluster algebras revisited*, Abel Symp. 8 (2013),
arXiv:1203.0277; valued quivers throughout). It is proved by M1 (`Skew.speyerThomasS_onlyIf`), so `stAllS`
discharges it. Below: the unconditional versions.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ}

/-- **Seed orders, skew-symmetrizable** (writeup Proposition `seedorder`; library `seedOrder`): in the
Speyer–Thomas order `σ` of the `c`-vectors of a seed of an upper labelled skew-symmetrizable `B⁰`,
(a) `χ₀(c_{σ a}, c_{σ b}) = U(B^t, σ)` for the companion with symmetrizer `d`, (b) `StOk`,
(c) the reflections `s_{c_a}` generate `W`, (d) positive vectors come first, (e) all are real roots. -/
theorem seedOrderS {B0 : Mat n} (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ a b, bil (companionS d B0) ((seedOf B0 ks).cvec (σ a)) ((seedOf B0 ks).cvec (σ b)) =
        companionAtS d (seedOf B0 ks).B σ a b) ∧
      StOk (companionAtS d (seedOf B0 ks).B σ)
        (fun a => if Nonneg ((seedOf B0 ks).cvec (σ a)) then 1 else -1) ∧
      (∀ i, ∃ L : List (Fin n), rS B0 i =
        (L.map fun a => reflMatS d B0 ((seedOf B0 ks).cvec (σ a))).prod) ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (σ a)) ∧
        Nonneg ((seedOf B0 ks).cvec (σ b)))) ∧
      (∀ a, IsRealRoot (cartan B0) ((seedOf B0 ks).cvec (σ a))) :=
  seedOrderS_st stAllS h hup ks

/-- **Seed orders lie in `Λ`, skew-symmetrizable** (library `neville_fn`; the skew-symmetrizable case of
Neville–Thomas's theorem, proved here by Seven's chordless-cycle argument with signs, without their paper): for a
seed of an upper labelled skew-symmetrizable `Q₀`, some order `o` with `C_tᵀ U₀ C_t = U(B^t, o)` lies in
`Λ(B^t)`. -/
theorem neville_fnS {Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n)) :
    ∃ o : Equiv.Perm (Fin n),
      (∀ a b, bil (companionS d Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
        companionAtS d (seedOf Q0 ks).B o a b) ∧ InLambda (seedOf Q0 ks).B o :=
  neville_fnS_st stAllS h hup ks

/-- **Theorem P, skew-symmetrizable** (corollary form; library `thmP`): every order `o` with
`C_tᵀ U₀ C_t = U(B^t, o)` lies in `Λ(B^t)`. -/
theorem thmPS {Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n))
    {o : Equiv.Perm (Fin n)}
    (hgram : ∀ a b, bil (companionS d Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
      companionAtS d (seedOf Q0 ks).B o a b) : InLambda (seedOf Q0 ks).B o :=
  thmPS_st stAllS h hup ks hgram

/-- **The c-vector companion is admissible** (Seven's admissible quasi-Cartan companion, symmetrized). -/
theorem cGramS_admissible {Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n)) :
    AdmissibleS d (cGramS d Q0 ks) (seedOf Q0 ks).B :=
  cGramS_admissible_st stAllS h hup ks

/-- **The guard**: every seed of a finite or affine acyclic skew-symmetrizable class has `|b_ij b_ji| ≤ 4`. -/
theorem abs_mul_le_four {Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n))
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (i j : Fin n) :
    |(seedOf Q0 ks).B i j * (seedOf Q0 ks).B j i| ≤ 4 :=
  abs_mul_le_four_st stAllS h hup ks hpsd i j

/-- **Inputs of finite or affine type have a companion system** (library `compSys_of`). -/
theorem compSysS_of {B Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0) (hconn : IsConnected Q0)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (hn : 0 < n) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q0 = relabel π B) : Nonempty (CompSysS (d ∘ π.symm) B) :=
  compSysS_of_st stAllS h hup hconn hpsd hn hks

/-- **Completeness of the UNIT branch on finite/affine skew-symmetrizable classes.** -/
theorem decideUnitCS_true {B Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0) (hconn : IsConnected Q0)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (hn : 0 < n) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q0 = relabel π B) : (decideUnitCS B).val = true :=
  decideUnitCS_true_st stAllS h hup hconn hpsd hn hks

end QuiverMutation.SkewP
