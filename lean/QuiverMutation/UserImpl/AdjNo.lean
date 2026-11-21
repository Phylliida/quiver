import QuiverMutation.UserImpl.AdjYes
import QuiverMutation.UserImpl.No
import QuiverMutation.AdjDescent.AnyClass

/-!
# The adjacent program at the best class; the entry-cap safety property `EntryBoundOK`

## The whole program
`is_mutation_acyclic_adj(U, s)`: `beacon_vector` with a REAL parameter `s` (`beaconOfR`,
`AdjBeaconOK`; Sage's default is the algebraic `s = AA(2)^(1/(2*(n+1)))`, `sageS n`), the
`certify` window `certify_window(lam_plus, v_plus, v_minus, s)` (`adjWindow`, with Sage's fallback
`40` when an eigenvector has a zero entry; `AdjWindowReturns`: its `while` loop stops), and the main
loop with cap `cap : Option ℕ` (`AdjRunsWith U s cap b`; `is_mutation_acyclic_adj U cap b` at the
default `s`). `adjRunsWith_yes`: a `True` is correct, capped or not.

## The safety property of the cap
`EntryBoundOK E n β`: for every `B` of size `n` mutation equivalent to a connected wild acyclic
quiver with `maxAbs B ≤ β`, every order `σ` of the best class (`InLambda B σ ∧ SageSelected`) and
every beacon Sage can compute at the default `s`, every family visited by the uncapped adjacent
program has entries `≤ E` (`EntryBoundOKAt E n β s` at a parameter `s`). Corollaries:
`capped_iff_of_entryBoundAt`/`capped_iff_of_entryBound` (on all such inputs the uncapped program
halts and the capped one returns the same answer), `is_mutation_acyclic_adj_capped_iff` (the whole
program, at the default `s`).

## The adjacent program at the best class (rational `s`, as in `no_best_class`)
* `astep_neg`: negating the functional negates the adjacent descent.
* `theoremB_at_adj`: `theoremB_at` for the adjacent descent (the same proof, with
  `AdjDescent.adj_descent_correct` in place of `TF.prop_descent`): at a transported order, for `s`
  among any `n + 1` positive rationals, no infinite `AStep` chain, positive heights, and every
  terminal state is obtuse in its own (unitriangular) order and certifies under the sign test.
  The terminal state is the full descent's endpoint up to order (`adj_descent_correct`: after a
  reindexing `Q` it is a `DStep`-terminal state reachable from the normalized simple family).
* `adj_halts_of_noInf`, `adj_no_at`, **`adj_no_best_class`**: the analogue of `no_best_class` for
  the adjacent program: at every `σ ∈ Λ(B)` with `SageSelected`, among any `n + 1` positive
  rationals some `s` makes the uncapped adjacent program halt and return `True` for every window
  `mmax ≥ sageWindow s λ₊ v₊ v₋`.
* **`adj_no_best_class_capped`**, `adj_no_best_class_entryBoundAt`: the same for the capped
  program, for every cap `E` that bounds the entries of the visited families (in particular under
  `EntryBoundOKAt E n β s`). So under the entry bound the capped program's `False` answers at the
  best class are correct: there it answers `True`.

Not covered: the uncapped adjacent program at the DEFAULT `s = 2^{1/(2(n+1))}` (irrational); the
existing genericity argument (`TF.exists_generic_s`) picks `s` among `n + 1` rationals. At the
default `s`, `EntryBoundOK` gives "capped = uncapped" on all inputs in scope, unconditionally.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### The whole program -/

/-- Sage's default `s = AA(2)^(1/(2*(n+1)))` (`s²` has degree `n + 1` over `ℚ`). -/
noncomputable def sageS (n : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * ((n : ℝ) + 1)))

lemma sageS_pos (n : ℕ) : 0 < sageS n := Real.rpow_pos_of_pos (by norm_num) _

/-- `beacon_vector` with a real parameter `s` (`beaconOf` for rational `s`):
```
    if w * x < 0:
        v_minus = -v_minus
    ...
    beacon_vector = s*v_plus + (1/s)*v_minus
```
-/
noncomputable def beaconOfR (U : Mat n) (s : ℝ) (vp vm : Fin n → ℝ) : Fin n → ℝ :=
  s • vp + (1 / s) • (if signForm U (vp + vm) < 0 then -vm else vm)

lemma beaconOfR_ratCast (U : Mat n) (s : ℚ) (vp vm : Fin n → ℝ) :
    beaconOfR U (s : ℝ) vp vm = beaconOf U s vp vm := rfl

/-- `ψ` is a beacon `beacon_vector(c, s, U)` can return, for a real `s > 0` (`BeaconOK` for
rational `s`). -/
def AdjBeaconOK (U : Mat n) (s : ℝ) (ψ : Fin n → ℝ) : Prop :=
  0 < s ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ),
    EigenOK U lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧ ψ = beaconOfR U s vp vm

lemma adjBeaconOK_of_beaconOK {U : Mat n} {s : ℚ} {ψ : Fin n → ℝ} (h : BeaconOK U s ψ) :
    AdjBeaconOK U (s : ℝ) ψ := by
  obtain ⟨hs, lp, lm, vp, vm, he, ep, em, rfl⟩ := h
  exact ⟨by exact_mod_cast hs, lp, lm, vp, vm, he, ep, em, rfl⟩

open Classical in
/-- Sage:
```
def certify_window(lam_plus, v_plus, v_minus, s):
    if any(x == 0 for x in v_plus) or any(x == 0 for x in v_minus): return 40
    r = [abs(v_minus[k]/v_plus[k]) for k in range(len(v_plus))]
    M = 0
    while not (s^2*lam_plus^(2*M) > max(r) and s^2*lam_plus^(-2*M) < min(r)):
        M += 1
    return M
```
(`window` is the least `M` with `WindowOK (s²) λ₊ v₊ v₋ M`; `AdjWindowReturns` says the `while`
loop stops.) -/
noncomputable def adjWindow (s lp : ℝ) (vp vm : Fin n → ℝ) : ℕ :=
  if (∃ k, vp k = 0) ∨ (∃ k, vm k = 0) then 40 else window (s ^ 2) lp vp vm

/-- `certify_window` returns (its `while` loop stops). -/
def AdjWindowReturns (s lp : ℝ) (vp vm : Fin n → ℝ) : Prop :=
  (∃ k, vp k = 0) ∨ (∃ k, vm k = 0) ∨ ∃ M, WindowOK (s ^ 2) lp vp vm M

/-- `is_mutation_acyclic_adj(U, s)` with entry cap `cap` (`none`: as written) returns `b`, for
some eigenvector choice Sage can make:
```
    beacon, mmax = beacon_vector(-U**-1 * U.T, s, U)
    ...
```
-/
def AdjRunsWith (U : Mat n) (s : ℝ) (cap : Option ℕ) (b : Bool) : Prop :=
  0 < s ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK U lp lm vp vm ∧ IsEchelon vp ∧
    IsEchelon vm ∧ AdjWindowReturns s lp vp vm ∧
    AdjRunsTo U (beaconOfR U s vp vm) cap (adjWindow s lp vp vm) b

/-- Sage:
```
def is_mutation_acyclic(U, s=None, print_reflections=False, return_Cs=False):
    n = U.dimensions()[0]
    ...
    if s is None: s = AA(2)^(1/(2*(n+1)))
```
at the default `s`, with cap `cap`. -/
def is_mutation_acyclic_adj (U : Mat n) (cap : Option ℕ) (b : Bool) : Prop :=
  AdjRunsWith U (sageS n) cap b

/-- **(Y) for the whole adjacent program**, capped or not, at every `s`. -/
theorem adjRunsWith_yes {U : Mat n} (hU : IsUnitri U) {s : ℝ} {cap : Option ℕ}
    (h : AdjRunsWith U s cap true) : MutationAcyclic (Uᵀ - U) := by
  obtain ⟨-, lp, lm, vp, vm, -, -, -, -, hr⟩ := h
  cases cap with
  | none => exact adj_yes hU _ _ hr
  | some E => exact adj_yes_capped hU _ E _ hr

/-! ### The safety property of the cap -/

/-- Every family visited by the uncapped adjacent program with beacon `ψ` has entries `≤ E`. -/
def VisitedBounded (U : Mat n) (ψ : Fin n → ℝ) (E : ℕ) : Prop :=
  ∀ C, Visited U ψ C → EntriesLe E C

/-- The inputs of the user's claim: `B` mutation equivalent to a connected wild acyclic upper
labelled quiver, `maxAbs B ≤ β`, and `σ` an order of the best class (`InLambda B σ` and Sage's
eigen data pass the `λ₊` or `λ₋` sign test). -/
def InScope (β : ℕ) (B : Mat n) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), IsSkew B0 ∧ UpperLabelled B0 ∧
    IsConnected B0 ∧ IsWild B0 ∧ mutateSeq ks B0 = relabel π B) ∧
  maxAbs B ≤ β ∧ InLambda B σ ∧ SageSelected (companionAt B σ)

/-- **The entry bound at a parameter `s`**: on every input in scope, for every beacon that
`beacon_vector` can return at `s`, every family visited by the uncapped adjacent program has
entries `≤ E`. -/
def EntryBoundOKAt (E n β : ℕ) (s : ℝ) : Prop :=
  ∀ (B : Mat n) (σ : Equiv.Perm (Fin n)), InScope β B σ →
    ∀ ψ, AdjBeaconOK (companionAt B σ) s ψ → VisitedBounded (companionAt B σ) ψ E

/-- **`EntryBoundOK E n β`, the safety property of the patch** (to be proved for an explicit `E`):
the entry bound at Sage's default `s = 2^{1/(2(n+1))}`. -/
def EntryBoundOK (E n β : ℕ) : Prop := EntryBoundOKAt E n β (sageS n)

/-- **Corollary of the entry bound** (any `s`): on every input in scope and every beacon at `s`,
the uncapped adjacent program halts, and the capped program returns `b` iff the uncapped one
does. -/
theorem capped_iff_of_entryBoundAt {E β : ℕ} {s : ℝ} (hE : EntryBoundOKAt E n β s)
    {B : Mat n} {σ : Equiv.Perm (Fin n)} (hin : InScope β B σ) {ψ : Fin n → ℝ}
    (hψ : AdjBeaconOK (companionAt B σ) s ψ) (mmax : ℕ) :
    (∃ b, AdjReturns (companionAt B σ) ψ mmax b) ∧
      ∀ b, AdjReturnsCapped (companionAt B σ) ψ E mmax b ↔ AdjReturns (companionAt B σ) ψ mmax b :=
  ⟨adjReturns_exists_of_bounded (hE B σ hin ψ hψ) mmax,
    fun _ => adjReturnsCapped_iff_of_bounded (hE B σ hin ψ hψ)⟩

/-- **Corollary of `EntryBoundOK`**: at Sage's default `s`, on every input in scope, the
uncapped adjacent program halts and the capped program returns the same answer. -/
theorem capped_iff_of_entryBound {E β : ℕ} (hE : EntryBoundOK E n β) {B : Mat n}
    {σ : Equiv.Perm (Fin n)} (hin : InScope β B σ) {ψ : Fin n → ℝ}
    (hψ : AdjBeaconOK (companionAt B σ) (sageS n) ψ) (mmax : ℕ) :
    (∃ b, AdjReturns (companionAt B σ) ψ mmax b) ∧
      ∀ b, AdjReturnsCapped (companionAt B σ) ψ E mmax b ↔ AdjReturns (companionAt B σ) ψ mmax b :=
  capped_iff_of_entryBoundAt hE hin hψ mmax

/-- **The whole program** at the default `s`: under `EntryBoundOK`, on every input in scope, the
patched `is_mutation_acyclic_adj` returns `b` iff the unpatched one does. -/
theorem is_mutation_acyclic_adj_capped_iff {E β : ℕ} (hE : EntryBoundOK E n β) {B : Mat n}
    {σ : Equiv.Perm (Fin n)} (hin : InScope β B σ) (b : Bool) :
    is_mutation_acyclic_adj (companionAt B σ) (some E) b ↔
      is_mutation_acyclic_adj (companionAt B σ) none b := by
  unfold is_mutation_acyclic_adj AdjRunsWith
  constructor
  · rintro ⟨hs, lp, lm, vp, vm, he, ep, em, hw, hr⟩
    exact ⟨hs, lp, lm, vp, vm, he, ep, em, hw, (adjReturnsCapped_iff_of_bounded
      (hE B σ hin _ ⟨hs, lp, lm, vp, vm, he, ep, em, rfl⟩)).1 hr⟩
  · rintro ⟨hs, lp, lm, vp, vm, he, ep, em, hw, hr⟩
    exact ⟨hs, lp, lm, vp, vm, he, ep, em, hw, (adjReturnsCapped_iff_of_bounded
      (hE B σ hin _ ⟨hs, lp, lm, vp, vm, he, ep, em, rfl⟩)).2 hr⟩

/-! ### Negating the functional -/

lemma bil_negs (S : Mat n) (x y : Vec n) : bil S (-x) (-y) = bil S x y := by
  simp [bil, mulVec_neg, dotProduct_neg]

lemma gram_neg (U : Mat n) (Γ : Fin n → Vec n) : gram U (fun i => -Γ i) = gram U Γ := by
  ext a b; simp only [gram_apply, bil_negs]

/-- Negating the functional negates the adjacent descent. -/
lemma astep_neg {U : Mat n} {ψ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (h : AStep U ψ Γ Γ') :
    AStep U (-ψ) (fun i => -Γ i) (fun i => -Γ' i) := by
  cases h with
  | fwd π hπ p hp hα hdec =>
    have hπ' : IsUnitri (gram U ((fun i => -Γ i) ∘ π)) := by
      have : (fun i => -Γ i) ∘ π = fun i => -(Γ ∘ π) i := rfl
      rw [this, gram_neg]; exact hπ
    have hlow : bil U ((Γ ∘ π) ⟨p + 1, hp⟩) ((Γ ∘ π) ⟨p, by omega⟩) = 0 := by
      simpa using hπ.lower ⟨p + 1, hp⟩ ⟨p, by omega⟩ (Fin.lt_def.2 (by simp))
    have hlow' : bil U (((fun i => -Γ i) ∘ π) ⟨p + 1, hp⟩)
        (((fun i => -Γ i) ∘ π) ⟨p, by omega⟩) = 0 := by
      simp only [Function.comp_apply, bil_negs]; simpa using hlow
    have hα' : 0 < bil U ((fun i => -Γ i) (π ⟨p, by omega⟩)) ((fun i => -Γ i) (π ⟨p + 1, hp⟩)) := by
      simp only [bil_negs]; exact hα
    rw [hurwitz_true_apply U (Γ ∘ π) hp hlow] at hdec
    simp only [Function.comp_apply] at hdec
    have e : ∀ x y : Vec n, -y - bil U (-x) (-y) • -x = -(y - bil U x y • x) := by
      intro x y; rw [bil_negs]; module
    have hdec' : |ev (-ψ) (ST.hurwitz (U + Uᵀ) (true, p) ((fun i => -Γ i) ∘ π) ⟨p, by omega⟩)| <
        ev (-ψ) ((fun i => -Γ i) (π ⟨p + 1, hp⟩)) := by
      rw [hurwitz_true_apply U _ hp hlow']
      simp only [Function.comp_apply]
      rw [e, ev_neg_neg, ev_neg_neg]; exact hdec
    have hs := AStep.fwd (fun i => -Γ i) π hπ' p hp hα' hdec'
    rw [fwd_result_eq U (-ψ) _ hp hlow'] at hs
    rw [fwd_result_eq U ψ (Γ ∘ π) hp hlow]
    convert hs using 1
    funext i
    by_cases hi : i = ⟨p, by omega⟩
    · subst hi
      simp only [Function.update_self, Function.comp_apply]
      rw [e, normPos_neg_fun]
    · simp only [Function.update_of_ne hi, Function.comp_apply]
  | bwd π hπ p hp hα hdec =>
    have hπ' : IsUnitri (gram U ((fun i => -Γ i) ∘ π)) := by
      have : (fun i => -Γ i) ∘ π = fun i => -(Γ ∘ π) i := rfl
      rw [this, gram_neg]; exact hπ
    have hlow : bil U ((Γ ∘ π) ⟨p + 1, hp⟩) ((Γ ∘ π) ⟨p, by omega⟩) = 0 := by
      simpa using hπ.lower ⟨p + 1, hp⟩ ⟨p, by omega⟩ (Fin.lt_def.2 (by simp))
    have hlow' : bil U (((fun i => -Γ i) ∘ π) ⟨p + 1, hp⟩)
        (((fun i => -Γ i) ∘ π) ⟨p, by omega⟩) = 0 := by
      simp only [Function.comp_apply, bil_negs]; simpa using hlow
    have hα' : 0 < bil U ((fun i => -Γ i) (π ⟨p, by omega⟩)) ((fun i => -Γ i) (π ⟨p + 1, hp⟩)) := by
      simp only [bil_negs]; exact hα
    rw [hurwitz_false_apply U (Γ ∘ π) hp hlow] at hdec
    simp only [Function.comp_apply] at hdec
    have e : ∀ x y : Vec n, -x - bil U (-x) (-y) • -y = -(x - bil U x y • y) := by
      intro x y; rw [bil_negs]; module
    have hdec' : |ev (-ψ) (ST.hurwitz (U + Uᵀ) (false, p) ((fun i => -Γ i) ∘ π) ⟨p + 1, hp⟩)| <
        ev (-ψ) ((fun i => -Γ i) (π ⟨p, by omega⟩)) := by
      rw [hurwitz_false_apply U _ hp hlow']
      simp only [Function.comp_apply]
      rw [e, ev_neg_neg, ev_neg_neg]; exact hdec
    have hs := AStep.bwd (fun i => -Γ i) π hπ' p hp hα' hdec'
    rw [bwd_result_eq U (-ψ) _ hp hlow'] at hs
    rw [bwd_result_eq U ψ (Γ ∘ π) hp hlow]
    convert hs using 1
    funext i
    by_cases hi : i = ⟨p + 1, hp⟩
    · subst hi
      simp only [Function.update_self, Function.comp_apply]
      rw [e, normPos_neg_fun]
    · simp only [Function.update_of_ne hi, Function.comp_apply]

/-! ### Theorem B at a transported order, for the adjacent descent -/

/-- **`theoremB_at` for the adjacent descent.** At an order `σ` with transport data `L` (e.g. any
`σ ∈ Λ(B)`), for eigen-functionals `λ±` with the sign rule, and `n + 1` distinct positive
rationals: some `s` gives, for `ψ = s λ₊ + s⁻¹ λ₋`, no infinite chain of the adjacent descent
`AStep` from the normalized simple family, positive heights on every reached family, and at every
terminal family `Γ`: upper unitriangular and obtuse Gram matrix (in the order of `Γ`), and
`CertifyOK` in this order under the `λ₊` or `λ₋` sign test. -/
theorem theoremB_at_adj {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
    ∀ (lp lm x0 : Fin n → ℝ),
      (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
        sd.ρ * (lp ⬝ᵥ x)) →
      (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
        sd.ρ⁻¹ * (lm ⬝ᵥ x)) →
      (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B σ) x0 z) → 0 < chiR (companionAt B σ) x0 x0 →
      (∀ k, lp k ≠ 0) ∧ (∀ k, lm k ≠ 0) ∧
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        (∀ chain : ℕ → (Fin n → Vec n),
          chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
          ¬ ∀ k, AStep (companionAt B σ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
            (chain k) (chain (k + 1))) ∧
        ∀ Γ, Relation.ReflTransGen (AStep (companionAt B σ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
            (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ →
          (∀ i, 0 < ev ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (Γ i)) ∧
          ((∀ Γ', ¬ AStep (companionAt B σ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ Γ') →
            IsUnitri (gram (companionAt B σ) Γ) ∧
            (∀ a b, a < b → bil (companionAt B σ) (Γ a) (Γ b) ≤ 0) ∧
            (SignTest (companionAt B σ) lp ∨ SignTest (companionAt B σ) lm →
              CertifyOK B σ 1 Γ)) := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
  have hF := axisFacts hskew0 hup0 hconn0 hwild0 sd
  obtain ⟨hgram, hroots, hgenL⟩ := hL
  set U := companionAt B σ
  have hUunit : IsUnitri U := companion_isUnitri _
  have hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hUunit hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew0 hup0]
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B0).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨hcharp, fun lp lm x0 hlp hlm hx0 hpos => ?_⟩
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    TF.transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have hκm : κm ≠ 0 := fun h => by rw [h, mul_zero] at hκ; exact lt_irrefl _ hκ
  have hLe : ∀ k, toReal L *ᵥ (Pi.single k 1 : Fin n → ℝ) = vR (L *ᵥ simple k) := by
    intro k
    rw [show (Pi.single k 1 : Fin n → ℝ) = vR (simple k) by
      ext j; simp [vR, simple, Pi.single_apply], toReal_mulVec]
  have hlpk : ∀ k, lp k = -κp * ev (pF sd) (L *ᵥ simple k) := by
    intro k
    have := hlp' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, pF, neg_dotProduct]; ring
  have hlmk : ∀ k, lm k = -κm * ev (qF sd) (L *ᵥ simple k) := by
    intro k
    have := hlm' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, qF, neg_dotProduct]; ring
  have hlp0 : ∀ k, lp k ≠ 0 := fun k => by
    rw [hlpk]; exact mul_ne_zero (neg_ne_zero.2 hκp) (hF.pq_ne (hroots k)).1
  have hlm0 : ∀ k, lm k ≠ 0 := fun k => by
    rw [hlmk]; exact mul_ne_zero (neg_ne_zero.2 hκm) (hF.pq_ne (hroots k)).2
  refine ⟨hlp0, hlm0, fun S hS hSpos => ?_⟩
  -- a generic value of `s`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  obtain ⟨s, hsS, hsgen⟩ := TF.exists_generic_s hskew0 hup0 sd hA S hS hSpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd hκ hlp' hlm' hs0
  have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
    simp only [A]; field_simp
  rw [huA] at hu hψ
  refine ⟨s, hsS, ?_⟩
  set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
  set u := A / (s : ℝ) ^ 2
  have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd u) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  have hφgen := phiU_generic' hskew0 hup0 hconn0 hwild0 sd hu hsgen
  have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
    intro a; rw [hψv]
    exact mul_ne_zero (mul_ne_zero hs0.ne' hκp) (hφgen _ (hroots a))
  -- the final step: certificates at the output
  have hfinish : ∀ (Γ : Fin n → Vec n) (π' : Equiv.Perm (Fin n)),
      IsUnitri (gramOf U Γ π') → (∀ a b, a < b → gramOf U Γ π' a b ≤ 0) →
      (∃ (ks' : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
        mutateSeq ks' B0 = relabel π0 (quiverOfGram (gramOf U Γ π'))) →
      (SignTest U lp ∨ SignTest U lm) → CertifyOK B σ π' Γ := by
    intro Γ π' hG1 hG2 ⟨ks', π0, hmut⟩ htest
    set G := gramOf U Γ π'
    have hconnQ : IsConnected (quiverOfGram G) := isConnected_of_mutateSeq_eq hconn0 hmut
    have hQskew := quiverOfGram_isSkew G
    have hQup := quiverOfGram_upper hG2
    have hcoxQ : reflProd (U + Uᵀ) simple * colMat (Γ ∘ π') =
        colMat (Γ ∘ π') * coxeter (quiverOfGram G) := by
      have := coxeter_conj_of_gram hUunit hG1 rfl
      rwa [coxeter, cartan_eq_companion_add hQskew hQup, companion_quiverOfGram hG1]
    have hdetP := det_isUnit_of_gram hUunit hG1 rfl
    have hcpQ : (coxeter (quiverOfGram G)).charpoly = (coxeter B0).charpoly := by
      rw [← charpoly_eq_of_conj hdetP hcoxQ, hcharp]
    have hpolyQ : coxPoly ℂ B0 = coxPoly ℂ (quiverOfGram G) :=
      coxPoly_eq_of_charpoly hcpQ.symm ℂ
    have hwildQ := isWild_of_coxPoly_eq hpolyQ hwild0
    obtain ⟨sdQ⟩ := spectralData_nonempty hQskew hQup hconnQ hwildQ
    have hρ : sd.ρ = sdQ.ρ := rho_eq_of_coxPoly_eq hpolyQ sd sdQ
    rcases htest with ⟨hne, g, hg, hst⟩ | ⟨hne, g, hg, hst⟩
    · exact certexists_plus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lp)
        (fun x => by rw [hlp x, hρ]) hne hg hst
    · exact certexists_minus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lm)
        (fun x => by rw [hlm x, hρ]) hne hg hst
  have hg1 : ∀ Γ : Fin n → Vec n, gramOf U Γ 1 = gram U Γ := fun Γ => by
    rw [gramOf, comp_one_perm, colMat_gram]
  have hob1 : ∀ Γ : Fin n → Vec n, (∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) →
      ∀ a b, a < b → gramOf U Γ 1 a b ≤ 0 := fun Γ h a b hab => by
    rw [hg1, gram_apply]; exact h a b hab
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `η < 0`: run the adjacent descent for `-ψ` and negate
    have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd u) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψv]; ring
    have hη' : 0 < -((s : ℝ) * κp) := by nlinarith
    obtain ⟨hterm, hout⟩ := adj_descent_correct hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit
      hroots hgenL hη' hu hsgen hψ'
    have hht := heights_pos_of_transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη' hu hsgen hψ'
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    have hneg_reach : ∀ Γ, Relation.ReflTransGen (AStep U ψ) (fun a => normPos ψ (simple a)) Γ →
        Relation.ReflTransGen (AStep U (-ψ)) (fun a => normPos (-ψ) (simple a))
          (fun i => -Γ i) := by
      intro Γ hreach
      rw [← hΓ0]
      induction hreach with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (astep_neg hstep)
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => astep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' := hneg_reach Γ hreach
      refine ⟨fun i => ?_, fun hΓterm => ?_⟩
      · obtain ⟨Q, hQ⟩ := reach_dstep hreach'
        have := hht _ hQ (Q.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        rwa [ev_neg_neg] at this
      have hterm' : ∀ Γ', ¬ AStep U (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := astep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      obtain ⟨hG1, hG2, -, -, ks', π0, hmut⟩ := hout _ hreach' hterm'
      rw [gram_neg] at hG1 hmut
      simp only [bil_negs] at hG2
      exact ⟨hG1, hG2, fun htest => hfinish Γ 1 (by rw [hg1]; exact hG1) (hob1 Γ hG2)
        ⟨ks', π0, by rw [hg1]; exact hmut⟩ htest⟩
  · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
    obtain ⟨hterm, hout⟩ := adj_descent_correct hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit
      hroots hgenL hη hu hsgen hψv
    have hht := heights_pos_of_transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη hu hsgen hψv
    refine ⟨hterm, fun Γ hreach => ⟨fun i => ?_, fun hΓterm => ?_⟩⟩
    · obtain ⟨Q, hQ⟩ := reach_dstep hreach
      have := hht _ hQ (Q.symm i)
      simpa using this
    · obtain ⟨hG1, hG2, -, -, ks', π0, hmut⟩ := hout Γ hreach hΓterm
      exact ⟨hG1, hG2, fun htest => hfinish Γ 1 (by rw [hg1]; exact hG1) (hob1 Γ hG2)
        ⟨ks', π0, by rw [hg1]; exact hmut⟩ htest⟩

/-! ### Halting and `True` at the best class -/

/-- No infinite chain of the adjacent descent starts at the normalized simple family. -/
def NoInfiniteAdjDescent (U : Mat n) (ψ : Fin n → ℝ) : Prop :=
  ∀ chain : ℕ → (Fin n → Vec n), chain 0 = initFamily ψ →
    ¬ ∀ k, AStep U ψ (chain k) (chain (k + 1))

/-- **Halting of the uncapped adjacent program** from the absence of infinite `AStep` chains. -/
theorem adj_halts_of_noInf {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ}
    (h : NoInfiniteAdjDescent U ψ) (mmax : ℕ) : ∃ b, AdjReturns U ψ mmax b := by
  by_contra hno
  push Not at hno
  set f := loopBody U ψ none mmax with hf
  have hrun : ∀ k, ∃ C, f^[k] (.run (initFamily ψ)) = .run C := by
    intro k
    cases hk : f^[k] (.run (initFamily ψ)) with
    | run C => exact ⟨C, rfl⟩
    | done b => exact absurd (⟨k, hk⟩ : AdjRunsTo U ψ none mmax b) (hno b)
  choose Cs hCs using hrun
  have hstep : ∀ k, ∃ r, adjStep U ψ (Cs k) = some r ∧ r.2 = Cs (k + 1) := by
    intro k
    have h1 := hCs (k + 1)
    rw [Function.iterate_succ_apply', hCs k] at h1
    cases ha : adjStep U ψ (Cs k) with
    | none => rw [hf, loopBody_none (not_capHit_none _) ha] at h1; cases h1
    | some r => rw [hf, loopBody_some (not_capHit_none _) ha] at h1; exact ⟨r, rfl, LoopState.run.inj h1⟩
  have hvis : ∀ k, Visited U ψ (Cs k) := fun k => ⟨k, (iterate_none_run k _ _).1 (hCs k)⟩
  refine h Cs ?_ fun k => ?_
  · have := hCs 0
    simp only [Function.iterate_zero, id] at this
    exact (LoopState.run.inj this).symm
  · obtain ⟨r, hr, hr2⟩ := hstep k
    rw [← hr2]; exact adjStep_astep ((hvis k).reach hU).2 hr

/-- `certify` does not depend on the order of the rows of `Γ`. -/
lemma certify_isSome_of_comp {U : Mat n} (hU : IsUnitri U) {C : Fin n → Vec n}
    (Q : Equiv.Perm (Fin n)) {mmax : ℕ} (h : (certify U (Matrix.of (C ∘ Q)) mmax).isSome)
    (hdet : IsUnit (colMat (C ∘ Q)).det) : (certify U (Matrix.of C) mmax).isSome := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hmm, g, r, hg, hr, hne, hsc, hst⟩ := certify_sound hU hdet Q.symm hm
  have hCQ : (C ∘ ⇑Q) ∘ ⇑Q.symm = C ∘ ⇑(1 : Equiv.Perm (Fin n)) := by funext a; simp
  rw [hCQ] at hr
  exact certify_complete hU 1 hmm hg r hr hne hsc hst

/-- **(N)+(T) for the adjacent program at a transported order**, with the explicit window: for
every `s`-independent eigen choice passing the `λ₊` or the `λ₋` sign test, among any `n + 1`
distinct positive rationals some `s` gives no infinite `AStep` chain, a halting loop, and
`AdjReturns U ψ mmax true` for every `mmax ≥ sageWindow s λ₊ v₊ v₋`. -/
theorem adj_no_at {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
    ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm →
      SignTest (companionAt B σ) vp ∨ SignTest (companionAt B σ) vm →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        NoInfiniteAdjDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        (∀ mmax, ∃ b, AdjReturns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax b) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjReturns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨hcp, hB⟩ := theoremB_at_adj hskew0 hup0 hconn0 hwild0 sd σ hL
  refine ⟨hcp, fun lp lm vp vm h htest S hS hSpos => ?_⟩
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri _
  obtain ⟨hlpρ, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  obtain ⟨hp0, hm0, hrest⟩ := hB vp (sageVm U vp vm) x0 hvp hvm hx0 hpos
  have htest' : SignTest U vp ∨ SignTest U (sageVm U vp vm) :=
    htest.imp id signTest_sageVm
  obtain ⟨s, hsS, hterm, hout⟩ := hrest S hS hSpos
  have hψ : beaconOf U s vp vm = (s : ℝ) • vp + (s : ℝ)⁻¹ • sageVm U vp vm := beaconOf_eq U s vp vm
  have hnoinf : NoInfiniteAdjDescent U (beaconOf U s vp vm) := by
    rw [hψ]; exact hterm
  have hhalt := adj_halts_of_noInf hU hnoinf
  refine ⟨s, hsS, hnoinf, hhalt, fun mmax hm => ?_⟩
  obtain ⟨b, hb⟩ := hhalt mmax
  obtain ⟨C, hv, hnone, hfin⟩ := adjReturns_iff.1 hb
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  have hterminal : ∀ Γ', ¬ AStep U (beaconOf U s vp vm) C Γ' := (adjStep_none_iff hgram).1 hnone
  rw [hψ] at hreach hterminal
  obtain ⟨hheights, hfinal⟩ := hout C hreach
  obtain ⟨-, hob, hcert⟩ := hfinal hterminal
  obtain ⟨m, g, r, hg, hr, hne, hsc, hst⟩ := hcert htest'
  -- the reindexed family is reached by moves
  obtain ⟨Q, hQ⟩ := reach_dstep hreach
  have hS := isCartanLike_symm_of_unitri hU
  have hreachQ : Reachable (U + Uᵀ) (C ∘ Q) :=
    reachable_of_chain hS hQ (reachable_initFamily hS (two_le_of_wild hskew0 hup0 hwild0) _)
  have hCQ : (C ∘ ⇑Q) ∘ ⇑Q.symm = C := by funext a; simp
  have hG1 : IsUnitri ((colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm))ᵀ * U * colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm)) := by
    rw [hCQ, colMat_gram]; exact hgram
  have hG2 : ∀ a b, a < b →
      ((colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm))ᵀ * U * colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm)) a b ≤ 0 := by
    intro a b hab; rw [hCQ, colMat_gram, gram_apply]; exact hob a b hab
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  have hθpos : ∀ i, 0 < (s : ℝ) ^ 2 * (vp ⬝ᵥ vR ((C ∘ Q) i)) +
      sageVm U vp vm ⬝ᵥ vR ((C ∘ Q) i) := by
    intro i
    have h1 := hheights (Q i)
    rw [ev_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 := mul_pos hs0 h1
    have e : (s : ℝ) * ((s : ℝ) * (vp ⬝ᵥ vR (C (Q i))) +
        (s : ℝ)⁻¹ * (sageVm U vp vm ⬝ᵥ vR (C (Q i)))) =
        (s : ℝ) ^ 2 * (vp ⬝ᵥ vR (C (Q i))) + sageVm U vp vm ⬝ᵥ vR (C (Q i)) := by
      field_simp
    simp only [Function.comp_apply]
    linarith
  have hm0' : ∀ k, vm k ≠ 0 := fun k h0 => hm0 k (by
    rw [← abs_eq_zero, abs_sageVm, h0, abs_zero])
  have hwin : WindowOK ((s : ℝ) ^ 2) sd.ρ vp (sageVm U vp vm) (sageWindow s lp vp vm) := by
    rw [windowOK_abs (abs_sageVm U vp vm), sageWindow, hlpρ]
    exact window_spec (exists_windowOK (by positivity) sd.one_lt hp0 hm0')
  have hcertQ : CertifyAt B σ Q.symm (C ∘ Q) m := ⟨g, r, hg, by rw [hCQ]; exact hr, hne, hsc, hst⟩
  have hcQ := certify_window σ hreachQ Q.symm hG1 hG2 sd.one_lt hvp hvm (by positivity) hθpos
    hwin hm hcertQ
  have hc := certify_isSome_of_comp hU Q hcQ (isUnit_det_of_gram hU hG1)
  have htrue : adjFinal U C mmax = true := by
    simp only [adjFinal, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun a b hab => by rw [adjGram_apply]; exact hob a b hab, hc⟩
  rw [htrue] at hfin
  subst hfin
  exact hb

/-- **(N)+(T) for the adjacent program at every order of the best class** (the analogue of
`no_best_class`). Let `B` be mutation equivalent to a connected wild acyclic upper labelled `B⁰`
and `σ ∈ Λ(B)` with `SageSelected`. Among any `n + 1` distinct positive rationals some `s` has:
`beacon_vector(c, s, U)` returns, and for every beacon it can return, no infinite `AStep` chain
starts at the normalized simple family, the adjacent program halts, and it returns `True` for
every `certify` window `mmax ≥ sageWindow s λ₊ v₊ v₋`. -/
theorem adj_no_best_class {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm →
        NoInfiniteAdjDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        (∀ mmax, ∃ b, AdjReturns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax b) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjReturns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  obtain ⟨hcp, h⟩ := adj_no_at hskew0 hup0 hconn0 hwild0 sd σ hL
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  intro S hS hSpos
  obtain ⟨s, hsS, hnoinf, hhalt, hret⟩ := h lp lm vp vm he htest S hS hSpos
  refine ⟨s, hsS, beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp (hSpos s hsS),
    fun lp' lm' vp' vm' he' ep' em' => ?_⟩
  obtain ⟨rfl, rfl⟩ :=
    eigenOK_unique hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he he' ep em ep' em'
  obtain ⟨hlp, -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  obtain ⟨hlp', -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he'
  rw [show lp' = lp by rw [hlp, hlp']]
  exact ⟨hnoinf, hhalt, hret⟩

/-- **The capped adjacent program at the best class.** Same setting as `adj_no_best_class`: among
any `n + 1` distinct positive rationals some `s` has: for every beacon Sage can return and every
cap `E` bounding the entries of all visited families, the capped program returns `True` for
every window `mmax ≥ sageWindow s λ₊ v₊ v₋`. (So under the entry bound, the capped program's
`False` answers at the best class are correct.) -/
theorem adj_no_best_class_capped {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm → ∀ E : ℕ,
        VisitedBounded (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) E →
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjReturnsCapped (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) E mmax true := by
  intro S hS hSpos
  obtain ⟨s, hsS, hex, h⟩ := adj_no_best_class hskew0 hup0 hconn0 hwild0 hks hσ hsel S hS hSpos
  refine ⟨s, hsS, hex, fun lp lm vp vm he ep em E hE mmax hm => ?_⟩
  exact adjReturnsCapped_of_adjReturns ((h lp lm vp vm he ep em).2.2 mmax hm) hE

/-- **NO-correctness of the capped program under the entry bound** (`EntryBoundOKAt` at the
selected rational `s`): on every input in scope, among any `n + 1` distinct positive rationals
some `s` has: if the entry bound holds at `s`, the capped program returns `True` for every beacon
Sage can return and every window `mmax ≥ sageWindow s λ₊ v₊ v₋`. -/
theorem adj_no_best_class_entryBoundAt {E β : ℕ} {B : Mat n} {σ : Equiv.Perm (Fin n)}
    (hin : InScope β B σ) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      EntryBoundOKAt E n β (s : ℝ) →
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm → ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjReturnsCapped (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) E mmax true := by
  obtain ⟨⟨B0, ks, π, hskew0, hup0, hconn0, hwild0, hks⟩, hβ, hσ, hsel⟩ := hin
  intro S hS hSpos
  obtain ⟨s, hsS, -, h⟩ :=
    adj_no_best_class_capped hskew0 hup0 hconn0 hwild0 hks hσ hsel S hS hSpos
  refine ⟨s, hsS, fun hE lp lm vp vm he ep em mmax hm => h lp lm vp vm he ep em E ?_ mmax hm⟩
  exact hE B σ ⟨⟨B0, ks, π, hskew0, hup0, hconn0, hwild0, hks⟩, hβ, hσ, hsel⟩ _
    ⟨by exact_mod_cast hSpos s hsS, lp, lm, vp, vm, he, ep, em, rfl⟩

end QuiverMutation.UserImpl
