import QuiverMutation.SelectPass
import QuiverMutation.ClusterStab
import QuiverMutation.ProperOrders
import QuiverMutation.AxisFactsProof

/-!
# Theorem `select`: some class passes (writeup `sec:select`, existence part)

On the `λ₊` side the pattern is re-rooted by sink rounds: the seed reached from the `m`-th root by
the path of `t` is `srcRep' m ++ ks`, whose `d`-vectors are `τ_C^m` of those of `t` at the level of
classes (`dvec_srcRep_append`, Theorem F2). For `m` large the transjective ones are preinjective, so
`Φ^{-m} C` stops depending on `m` (`stable_C_plus'`, `Comb/TauShift.lean`); for `m` larger still the
`c`-vectors have the signs of `ℓ⁺` (`signstable_plus_cls`, Perron limit). At such a seed the seed
order passes the `λ₊` test with `λ₊ = ℓ⁺ ∘ L` (`select_exists_cls`). No derived or cluster category
is used (axiom-removal milestone M-A5); the versions in namespace `DerivedModel` with a cluster
model keep their statements and call the class-level ones (except `stable_C_plus`, kept as it was).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

section Cls

variable {B0 : Mat n}

/-- `ℓ⁺` does not vanish on real roots. -/
lemma ellP_ne_zero_of_realRoot_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {β : Vec n}
    (hβ : IsRealRoot (cartan B0) β) : ev (ellP sd) β ≠ 0 := by
  have hp : ∀ v, ev (ellP sd) v = -ev (pF sd) v := fun v => by
    simp only [pF, ev_neg_fun, neg_neg]
  rw [hp, neg_ne_zero]
  exact (pq_ne_zero hskew hup hconn hwild sd hβ).1

/-- For large `k`, `Φ^k w` has the sign of `ℓ⁺(w)` (Perron limit). -/
lemma eventual_sign_cls (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (w : Fin n → Vec n)
    (hℓne : ∀ a, ev (ellP sd) (w a) ≠ 0) : ∃ K : ℕ, ∀ k, K ≤ k → ∀ a,
      (Nonneg (coxeter B0 ^ k *ᵥ w a) ↔ 0 < ev (ellP sd) (w a)) := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ∀ a i, 0 < ev (ellP sd) (w a) *
      ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ vR (w a))) i := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp
      (perron_limit_plus hskew hup hconn hwild sd (vR (w a)))
    have hpos : 0 < ev (ellP sd) (w a) *
        ((ellP sd ⬝ᵥ vR (w a) / ellP sd ⬝ᵥ sd.yp) • sd.yp) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← ev_eq_dotProduct]
      have := sd.yp_pos i
      have hyp := ellP_yp_pos_comb hskew hup hconn hwild sd
      have h2 : 0 < ev (ellP sd) (w a) * ev (ellP sd) (w a) := mul_self_pos.2 (hℓne a)
      have : ev (ellP sd) (w a) * (ev (ellP sd) (w a) / ellP sd ⬝ᵥ sd.yp * sd.yp i) =
          (ev (ellP sd) (w a) * ev (ellP sd) (w a)) / ellP sd ⬝ᵥ sd.yp * sd.yp i := by ring
      rw [this]; positivity
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
      (lt_mem_nhds hpos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K, fun k hk a => ?_⟩
  have hcoord : ∀ i, 0 < ev (ellP sd) (w a) * ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := by
    intro i
    have h := hK k hk a i
    have e : ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ vR (w a))) i =
        (sd.ρ ^ k)⁻¹ * ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := by
      rw [← DerivedModel.toReal_pow, toReal_mulVec]; simp [vR]
    rw [e] at h
    have hρk : 0 < (sd.ρ ^ k)⁻¹ := by have := sd.one_lt; positivity
    nlinarith
  constructor
  · intro hnn
    by_contra hle; push Not at hle
    have := hcoord i0
    have h0 : (0 : ℝ) ≤ ((coxeter B0 ^ k *ᵥ w a) i0 : ℝ) := by exact_mod_cast hnn i0
    rcases eq_or_lt_of_le hle with h | h
    · exact hℓne a h
    · nlinarith
  · intro hpos i
    have := hcoord i
    have : (0 : ℝ) < ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := pos_of_mul_pos_right this hpos.le
    exact_mod_cast this.le

/-- **`λ₊`-sign-stable seeds**: some seed with the same exchange matrix has `c`-vectors whose signs
are those of `ℓ⁺` (class level: `stable_C_plus'` with `TclassSep` from `tclassSep`). -/
theorem signstable_plus_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n)
    (ks : List (Fin n)) : ∃ ks' : List (Fin n), (seedOf B0 ks').B = (seedOf B0 ks).B ∧
      ∀ a, ev (ellP sd) ((seedOf B0 ks').cvec a) ≠ 0 ∧
        (Nonneg ((seedOf B0 ks').cvec a) ↔ 0 < ev (ellP sd) ((seedOf B0 ks').cvec a)) := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨M, hM⟩ := stable_C_plus' hskew hup (tclassSep hskew hup hconn hwild) ks
  set W := coxPow (companion_isUnitri B0) (-(M : ℤ)) * (seedOf B0 (srcRep' n M ++ ks)).C
  set w : Fin n → Vec n := fun a => W *ᵥ simple a
  have hroot : ∀ a, IsRealRoot (cartan B0) (w a) := by
    intro a
    have hc := ((speyerThomas B0 hskew hup (seedOf B0 (srcRep' n M ++ ks)).cvec).1
      ⟨_, 1, fun _ => rfl⟩).1 a
    have hW := isW_coxPow (companion_isUnitri B0) (-(M : ℤ))
    rw [← cartan_eq_companion_add hskew hup] at hW
    have : w a =
        coxPow (companion_isUnitri B0) (-(M : ℤ)) *ᵥ (seedOf B0 (srcRep' n M ++ ks)).cvec a := by
      simp only [w, W, ← mulVec_mulVec, ← col_eq_mulVec_simple]; rfl
    rw [this]; exact hW.isRealRoot hc
  have hℓ : ∀ a, ev (ellP sd) (w a) ≠ 0 := fun a =>
    ellP_ne_zero_of_realRoot_cls hskew hup hconn hwild sd (hroot a)
  obtain ⟨K, hK⟩ := eventual_sign_cls hskew hup hconn hwild sd i0 w hℓ
  set m := M + K
  have hCm : (seedOf B0 (srcRep' n m ++ ks)).C = coxeter B0 ^ m * W := by
    have h := hM m (by omega)
    rw [← coxPow_natCast_eq hskew hup, ← h, ← Matrix.mul_assoc, coxPow_mul_coxPow, add_neg_cancel]
    simp [coxPow]
  have hcv : ∀ a, (seedOf B0 (srcRep' n m ++ ks)).cvec a = coxeter B0 ^ m *ᵥ w a := by
    intro a
    rw [show (seedOf B0 (srcRep' n m ++ ks)).cvec a = (seedOf B0 (srcRep' n m ++ ks)).C *ᵥ simple a
      from col_eq_mulVec_simple _ _, hCm, ← mulVec_mulVec]
  refine ⟨srcRep' n m ++ ks, ?_, fun a => ?_⟩
  · rw [seedOf_B, seedOf_B, mutateSeq_append, mutateSeq_srcRep' hskew hup]
  · rw [hcv, ev_ellP_coxeter_pow hskew hup]
    have hρm : 0 < sd.ρ ^ m := by have := sd.one_lt; positivity
    refine ⟨mul_ne_zero hρm.ne' (hℓ a), ?_⟩
    rw [hK m (by omega) a]
    constructor
    · intro h; exact mul_pos hρm h
    · intro h; exact pos_of_mul_pos_right h hρm.le

/-- **Theorem `select`**, existence: if `B'` is in the mutation class of a connected wild acyclic
`B⁰`, some order of `B'` passes the `λ₊` test (with `λ₊ = ℓ⁺ ∘ L` for transport data `L`). Class
level: no derived or cluster category. -/
theorem select_exists_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) := by
  obtain ⟨ks', hB', hsgn⟩ := signstable_plus_cls hskew hup hconn hwild sd i0 ks
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hskew hup ks'
  have htB : (seedOf B0 ks').B = relabel π B' := by rw [hB', seedOf_B, hks]
  have hU : companionAt (seedOf B0 ks').B σ0 = companionAt B' (σ0.trans π) := by
    rw [htB]; simp only [companionAt, relabel_relabel]
  set L := colMat fun a => (seedOf B0 ks').cvec (σ0 a)
  have hLe : ∀ a, L *ᵥ simple a = (seedOf B0 ks').cvec (σ0 a) := fun a => colMat_mulVec_simple _ a
  refine ⟨σ0.trans π, L, ⟨?_, fun a => ?_, fun k => ?_⟩, fun a => ?_, ?_⟩
  · ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  · rw [hLe]; exact hroot0 a
  · obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => L *ᵥ simple a) = fun a => (seedOf B0 ks').cvec (σ0 a) := funext hLe
    rw [this]; exact isWgen_of_list l
  · rw [hLe]; exact (hsgn (σ0 a)).1
  · rw [← hU]
    intro a b hab
    have := hst0 a b hab
    simp only [hLe, ← (hsgn (σ0 a)).2, ← (hsgn (σ0 b)).2]
    exact this

/-- `select_exists_cls`, with the passing order in `Λ(B')` (Theorem P). -/
theorem select_exists_lambda_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) := by
  obtain ⟨ks', hB', hsgn⟩ := signstable_plus_cls hskew hup hconn hwild sd i0 ks
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hskew hup ks'
  have htB : (seedOf B0 ks').B = relabel π B' := by rw [hB', seedOf_B, hks]
  have hU : companionAt (seedOf B0 ks').B σ0 = companionAt B' (σ0.trans π) := by
    rw [htB]; simp only [companionAt, relabel_relabel]
  have hΛ : InLambda B' (σ0.trans π) := by
    have h := thmP hskew hup ks' hgram0
    rw [htB] at h
    exact h.of_relabel
  set L := colMat fun a => (seedOf B0 ks').cvec (σ0 a)
  have hLe : ∀ a, L *ᵥ simple a = (seedOf B0 ks').cvec (σ0 a) := fun a => colMat_mulVec_simple _ a
  refine ⟨σ0.trans π, L, hΛ, ⟨?_, fun a => ?_, fun k => ?_⟩, fun a => ?_, ?_⟩
  · ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  · rw [hLe]; exact hroot0 a
  · obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => L *ᵥ simple a) = fun a => (seedOf B0 ks').cvec (σ0 a) := funext hLe
    rw [this]; exact isWgen_of_list l
  · rw [hLe]; exact (hsgn (σ0 a)).1
  · rw [← hU]
    intro a b hab
    have := hst0 a b hab
    simp only [hLe, ← (hsgn (σ0 a)).2, ← (hsgn (σ0 b)).2]
    exact this

end Cls

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- If `Φ^{e m} d` is eventually constant along a family of seeds, so is `Φ^{e m} C`. -/
theorem stable_C_of_dvec (hskew : IsSkew B0) (hup : UpperLabelled B0) (path : ℕ → List (Fin n))
    (e : ℕ → ℤ) (M : ℕ) (w : Fin n → Vec n)
    (hw : ∀ m, M ≤ m → ∀ i, coxPow (companion_isUnitri B0) (e m) *ᵥ dvec B0 (path m) i = w i) :
    ∀ m, M ≤ m → coxPow (companion_isUnitri B0) (e m) * (seedOf B0 (path m)).C =
      coxPow (companion_isUnitri B0) (e M) * (seedOf B0 (path M)).C := by
  intro m hm
  set U := companion B0
  have hV : ∀ m', M ≤ m' → coxPow (companion_isUnitri B0) (e m') * dualBasis B0 (path m') =
      Matrix.of fun r i => w i r := by
    intro m' hm'
    ext r i
    have := congrFun (hw m' hm' i) r
    rw [Matrix.of_apply, ← this]
    simp [mulVec, dotProduct, mul_apply, dvec]
  have hkey : ∀ m', M ≤ m' → (Matrix.of fun r i => w i r)ᵀ * U *
      (coxPow (companion_isUnitri B0) (e m') * (seedOf B0 (path m')).C) = 1 := by
    intro m' hm'
    rw [← hV m' hm', transpose_mul]
    have hpres := coxPow_preserves (companion_isUnitri B0) (e m')
    calc (dualBasis B0 (path m'))ᵀ * (coxPow (companion_isUnitri B0) (e m'))ᵀ * U *
          (coxPow (companion_isUnitri B0) (e m') * (seedOf B0 (path m')).C)
        = (dualBasis B0 (path m'))ᵀ *
          ((coxPow (companion_isUnitri B0) (e m'))ᵀ * U * coxPow (companion_isUnitri B0) (e m')) *
          (seedOf B0 (path m')).C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hpres]; exact dualBasis_spec hskew hup _
  set A := (Matrix.of fun r i => w i r)ᵀ * U
  have h1 := hkey m hm
  have h2' := mul_eq_one_comm.1 (hkey M le_rfl)
  calc coxPow (companion_isUnitri B0) (e m) * (seedOf B0 (path m)).C
      = (coxPow (companion_isUnitri B0) (e M) * (seedOf B0 (path M)).C * A) *
        (coxPow (companion_isUnitri B0) (e m) * (seedOf B0 (path m)).C) := by
        rw [h2', Matrix.one_mul]
    _ = coxPow (companion_isUnitri B0) (e M) * (seedOf B0 (path M)).C := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]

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
        ← coxPow_natCast_eq hskew hup, coxPow_mul_coxPow, neg_add_cancel]
      simp [coxPow]
  choose b v hbv using hcase
  exact ⟨Finset.univ.sup b, stable_C_of_dvec hskew hup (fun m => srcRep n m ++ ks)
    (fun m => -(m : ℤ)) _ v
    (fun m hm i => hbv i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm))⟩

-- `D` is not used; the statement is kept for its users.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
include D in
/-- `ℓ⁺` does not vanish on real roots (`ellP_ne_zero_of_realRoot_cls`). -/
lemma ellP_ne_zero_of_realRoot (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {β : Vec n}
    (hβ : IsRealRoot (cartan B0) β) : ev (ellP sd) β ≠ 0 :=
  ellP_ne_zero_of_realRoot_cls hskew hup hconn hwild sd hβ

-- `D` is not used; the statement is kept for its users.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
include D in
/-- For large `k`, `Φ^k w` has the sign of `ℓ⁺(w)` (`eventual_sign_cls`). -/
lemma eventual_sign (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (w : Fin n → Vec n)
    (hℓne : ∀ a, ev (ellP sd) (w a) ≠ 0) : ∃ K : ℕ, ∀ k, K ≤ k → ∀ a,
      (Nonneg (coxeter B0 ^ k *ᵥ w a) ↔ 0 < ev (ellP sd) (w a)) :=
  eventual_sign_cls hskew hup hconn hwild sd i0 w hℓne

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

/-- **Corollary `perronNO`** (soundness of the new NO rules). Let `B'` be in the mutation class of a
connected wild acyclic `B⁰`, `o₀ ∈ Λ(B')`, and `z₀ ≠ 0` a Perron vector of `o₀` for `ρ`. Then `z₀` has no
zero entry, and some order `o ∈ Λ(B')` passes the `λ₊` test and is obtained from `o₀` by reversing
exactly the arrows between vertices where `z₀` has opposite signs (the Perron rule). So if `z₀` has a
zero entry, or the Perron-rule orientation does not pass, `B'` is not mutation-acyclic. Theorem M is
not used, and neither is a derived or cluster category (class level). -/
theorem perronNO_cls {m : ℕ} {B0 B' : Mat (m + 1)}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (i0 : Fin (m + 1)) (hB' : IsSkew B') {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0) {z0 : Fin (m + 1) → ℝ}
    (hz0 : IsPerronVec B' o0 sd.ρ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) := by
  obtain ⟨o, L, hΛ, hL, hne, hst⟩ := select_exists_lambda_cls hskew hup hconn hwild sd i0 hks
  have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
      wind B' o0 w = wind B' o w := fun ℓ w hw => by rw [ho0 ℓ w hw, hΛ ℓ w hw]
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  -- `λ₊ = ℓ⁺ ∘ L` and its Perron vector
  set lp : Fin (m + 1) → ℝ := (toReal L)ᵀ *ᵥ ellP sd
  have hlp : ∀ v : Fin (m + 1) → ℝ, lp ⬝ᵥ v = 1 * (ellP sd ⬝ᵥ (toReal L *ᵥ v)) := by
    intro v; rw [one_mul, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hlpa : ∀ a, lp a = ev (ellP sd) (L *ᵥ simple a) := by
    intro a
    have := hlp (Pi.single a 1)
    rw [one_mul, show lp ⬝ᵥ Pi.single a 1 = lp a by simp,
      show (Pi.single a (1 : ℝ) : Fin (m + 1) → ℝ) = vR (simple a) by
        ext i; simp [vR, simple, Pi.single_apply], toReal_mulVec, ← ev_eq_dotProduct] at this
    exact this
  have hdetU : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm,
      det_eq_one_of_unitri hU]; simp
  set z : Fin (m + 1) → ℝ := ((toReal U)ᵀ)⁻¹ *ᵥ lp
  have hz : ∀ v : Fin (m + 1) → ℝ, chiR U z v = lp ⬝ᵥ v := by
    intro v
    simp only [chiR, z]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hdetU, one_mulVec]
  have hpass := select_pass_cls hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hL
    one_ne_zero hlp
    (fun a => by rw [hlpa]; exact hne a) (Or.inl rfl)
    (by intro a b hab; simp only [one_mul, hlpa]; exact hst a b hab) hz
  -- the eigen-equation of `λ₊`
  have hcoxL : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have heig : ∀ v : Fin (m + 1) → ℝ, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ v) =
      sd.ρ * (lp ⬝ᵥ v) := by
    intro v
    rw [hlp, hlp, one_mul, one_mul, mulVec_mulVec, ← toReal_mul, ← hcoxL, toReal_mul,
      ← mulVec_mulVec, ellP_coxeter hskew hup]
  set zv : Fin (m + 1) → ℝ := fun x => z (o.symm x)
  have hzv : IsPerronVec B' o sd.ρ zv := isPerronVec_of_chi heig hz
  have hzvpos : ∀ x, 0 < zv x := fun x => by simpa using hpass (o.symm x)
  have hzvne : zv ≠ 0 := fun h => by have := hzvpos i0; rw [h] at this; simp at this
  have hline' : ∀ y, IsPerronVec B' o sd.ρ y → ∃ c : ℝ, y = c • zv := fun y hy =>
    perron_line hskew hup sd hL hy hzv hzvne
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  -- no zero entry
  have hnz : ∀ x, z0 x ≠ 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := exists_nat_potential hB' hw
    obtain ⟨c, hc⟩ := hline' _ (perronVec_of_pot hB' sd.ρ _ o0 o g rfl hg z0 hz0)
    have hcx := congrFun hc x
    simp only [hx, mul_zero, Pi.smul_apply, smul_eq_mul] at hcx
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 hcx.symm with h | h
      · exact h
      · exact absurd h (hzvpos x).ne'
    apply hz0ne
    funext y
    have hcy := congrFun hc y
    simp only [hc0, zero_smul, Pi.zero_apply] at hcy
    rcases mul_eq_zero.1 hcy with h | h
    · exact absurd h (pow_ne_zero _ (by linarith))
    · exact h
  refine ⟨hnz, o, L, hΛ, hL, hne, hst, fun v w hvw => ?_⟩
  exact perron_rule hB' hw hρ hz0 hnz hline' hzvpos hvw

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

end QuiverMutation

namespace QuiverMutation

open Matrix

/-- **Theorem `select`**, existence, unconditionally (class level; no derived or cluster category,
standard axioms only). -/
theorem select_exists' {n : ℕ} {B0 B' : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) := by
  exact select_exists_lambda_cls hskew hup hconn hwild sd i0 hks

/-- **Corollary `perronNO`**, unconditionally (class level; standard axioms only). -/
theorem perronNO' {m : ℕ} {B0 B' : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0)
    {z0 : Fin (m + 1) → ℝ} (hz0 : IsPerronVec B' o0 sd.ρ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) := by
  exact perronNO_cls hskew hup hconn hwild sd i0 hB' hks ho0 hz0 hz0ne

end QuiverMutation