import QuiverMutation.Q1Axis
import QuiverMutation.ReflClass

/-!
# Theorem B′: completeness of the axis walk (writeup Theorem `walk`)

Let `B` be mutation equivalent to a connected wild acyclic quiver `Q₀`. There is an order `σ` (the
seed order of a seed of the cluster pattern of a slice quiver `Q₁` of `Q₀`) such that, for every
choice of normalized Perron functionals `λ±` and every set `S` of `n + 1` positive rationals, some
`s ∈ S` has the following properties:

* every descent from `sλ₊ + s⁻¹λ₋` terminates;
* from every terminal basis `Γ₀`, the walk along the axis `θ ↦ θλ₊ + λ₋` in either direction never
  meets a chamber whose Euler Gram matrix is not triangular (in some order), and can always
  continue;
* in one of the two directions, after a fixed number `N` of steps — whatever the choices among
  coinciding walls — the walk reaches a basis at which the `m = 0` certificate test succeeds
  (`CertifyOK0`: the coordinates of `e_1, …, e_n` are sign-coherent up to a global sign and pass
  `StOk`).

Not formalized: the stopping rule of the algorithm ("until the sign patterns have stabilized, or
more than `n` walls were met in one period"); the walk here is unbounded. The proof uses
Theorem M but not Lemma `tau-shift` or the sign test.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The certificate test of the axis walk (`Certify` with `m = 0`). -/
def CertifyOK0 (B : Mat n) (σ π : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n) : Prop :=
  ∃ (g' : ℤ) (r : Fin n → Vec n), (g' = 1 ∨ g' = -1) ∧
    (∀ k, colMat (Γ ∘ π) *ᵥ r k = g' • simple k) ∧ (∀ k, r k ≠ 0) ∧
    (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧
    StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1)

lemma CertifyOK0.toCertifyOK {B : Mat n} {σ π : Equiv.Perm (Fin n)} {Γ : Fin n → Vec n}
    (h : CertifyOK0 B σ π Γ) : CertifyOK B σ π Γ := by
  obtain ⟨g', r, hg, hr, hr0, hsc, hst⟩ := h
  exact ⟨0, g', r, hg, fun k => by rw [hr k]; simp [coxPow], hr0, hsc, hst⟩

lemma CertifyOK0.of_neg {B : Mat n} {σ π : Equiv.Perm (Fin n)} {Γ : Fin n → Vec n}
    (h : CertifyOK0 B σ π (fun i => -Γ i)) : CertifyOK0 B σ π Γ := by
  obtain ⟨g', r, hg, hr, hr0, hsc, hst⟩ := h
  refine ⟨-g', r, by rcases hg with rfl | rfl <;> norm_num, fun k => ?_, hr0, hsc, hst⟩
  have hc : colMat ((fun i => -Γ i) ∘ π) = -colMat (Γ ∘ π) := by ext; simp [colMat]
  have h := hr k
  rw [hc, neg_mulVec] at h
  rw [neg_smul, ← h, neg_neg]

/-- The Euler Gram matrix of `Γ` is, in some order, upper unitriangular with nonpositive entries
above the diagonal. -/
def GramOK (U : Mat n) (Γ : Fin n → Vec n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsUnitri (gramOf U Γ π) ∧ ∀ a b, a < b → gramOf U Γ π a b ≤ 0

lemma GramOK.of_neg {U : Mat n} {Γ : Fin n → Vec n} (h : GramOK U (fun i => -Γ i)) :
    GramOK U Γ := by
  obtain ⟨π, h1, h2⟩ := h
  rw [gramOf_neg] at h1 h2
  exact ⟨π, h1, h2⟩

/-- Every basis reachable by the walk along `t ↦ a + t b` passes the Gram test, and the walk can
continue from it. -/
def WalkOK (U : Mat n) (a b : Fin n → ℝ) (Γ0 : Fin n → Vec n) : Prop :=
  ∀ Γ, Relation.ReflTransGen (WalkStep (U + Uᵀ) a b) Γ0 Γ →
    GramOK U Γ ∧ ∃ Γ', WalkStep (U + Uᵀ) a b Γ Γ'

/-- Every walk along `t ↦ a + t b` passes the certificate test after `N` steps. -/
def WalkReaches (B : Mat n) (σ : Equiv.Perm (Fin n)) (a b : Fin n → ℝ) (Γ0 : Fin n → Vec n) :
    Prop :=
  ∃ N : ℕ, ∀ walk : ℕ → (Fin n → Vec n), walk 0 = Γ0 →
    (∀ k < N, WalkStep (companionAt B σ + (companionAt B σ)ᵀ) a b (walk k) (walk (k + 1))) →
    ∃ π, CertifyOK0 B σ π (walk N)

lemma reach_neg {S : Mat n} {a b : Fin n → ℝ} {Γ0 Γ : Fin n → Vec n}
    (h : Relation.ReflTransGen (WalkStep S a b) Γ0 Γ) :
    Relation.ReflTransGen (WalkStep S (-a) (-b)) (fun i => -Γ0 i) (fun i => -Γ i) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (walkStep_neg hs)

lemma WalkOK.of_neg {U : Mat n} {a b : Fin n → ℝ} {Γ0 : Fin n → Vec n}
    (h : WalkOK U (-a) (-b) (fun i => -Γ0 i)) : WalkOK U a b Γ0 := by
  intro Γ hΓ
  obtain ⟨hg, Γ'', hs⟩ := h _ (reach_neg hΓ)
  refine ⟨hg.of_neg, fun i => -Γ'' i, ?_⟩
  have := walkStep_neg hs
  simpa using this

lemma WalkReaches.of_neg {B : Mat n} {σ : Equiv.Perm (Fin n)} {a b : Fin n → ℝ}
    {Γ0 : Fin n → Vec n} (h : WalkReaches B σ (-a) (-b) (fun i => -Γ0 i)) :
    WalkReaches B σ a b Γ0 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun walk h0 hw => ?_⟩
  obtain ⟨π, hπ⟩ := hN (fun k i => -walk k i) (by simp only [h0]) (fun k hk => walkStep_neg (hw k hk))
  exact ⟨π, hπ.of_neg⟩

lemma frame_reach {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) {a b a0 b0 : Fin n → ℝ} {ca cb : ℝ}
    (hca : 0 < ca) (hcb : 0 < cb) (ha : ∀ v, ev a v = ca * ev a0 (L *ᵥ v))
    (hb : ∀ v, ev b v = cb * ev b0 (L *ᵥ v)) {Γ0 Γ : Fin n → Vec n}
    (h : Relation.ReflTransGen (WalkStep S a b) Γ0 Γ) :
    Relation.ReflTransGen (WalkStep S0 a0 b0) (fun i => L *ᵥ Γ0 i) (fun i => L *ᵥ Γ i) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (walkStep_map hL hca hcb ha hb hs)

/-- A basis mapped by `L` onto a slice chamber passes the Gram test. -/
lemma gramOK_of_slice {B L U : Mat n} (hgram : Lᵀ * companion B * L = U) {Γ : Fin n → Vec n}
    (h : ∃ (w : Mat n) (σ' π : Equiv.Perm (Fin n)), DerivedModel.IsSliceChamber B w σ' ∧
      ∀ a, L *ᵥ Γ (π a) = w *ᵥ simple (σ' a)) : GramOK U Γ := by
  obtain ⟨w, σ', π, ⟨-, hG1, hG2, -⟩, hπ⟩ := h
  have hGram : gramOf U Γ π = (colMat fun a => w *ᵥ simple (σ' a))ᵀ * companion B *
      colMat fun a => w *ᵥ simple (σ' a) := by
    ext a b
    simp only [gramOf]
    rw [transpose_colMat_mul_mul_apply, transpose_colMat_mul_mul_apply, ← hgram,
      ← bil_mulVec_mulVec]
    simp only [Function.comp_apply, hπ]
  exact ⟨π, hGram ▸ hG1, fun a b hab => hGram ▸ hG2 a b hab⟩

namespace DerivedModel

variable {B : Mat n} (D : DerivedModel B)

/-- The walk on the side of `B'` (an order `σ` of a quiver `B'`, transported by `L` into the
derived model of `B`), started at a basis `Γ₀` whose image is the axis chamber at `u₀`, with target
the standard chamber, which is the axis chamber at `u₁`. -/
theorem walk_conclusion (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L B' : Mat n}
    {σ : Equiv.Perm (Fin n)}
    (hiso : Lᵀ * cartan B * L = companionAt B' σ + (companionAt B' σ)ᵀ)
    (hgram : Lᵀ * companion B * L = companionAt B' σ)
    (hcert : ∀ (π : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n), (∀ a, L *ᵥ Γ (π a) = simple a) →
      CertifyOK0 B' σ π Γ)
    {u0 u1 : ℝ} (hu0 : 0 < u0) (hu1 : 0 < u1) (hstd : ∀ x, D.uT sd x < u1 ↔ x.1 ≤ 0)
    {Γ0 : Fin n → Vec n} (h0 : D.WState sd (fun i => L *ᵥ Γ0 i) {x | D.uT sd x < u0})
    {a b : Fin n → ℝ} {ca cb : ℝ} (hca : 0 < ca) (hcb : 0 < cb)
    (ha : ∀ v, ev a v = ca * ev (ellP sd) (L *ᵥ v)) (hb : ∀ v, ev b v = cb * ev (qF sd) (L *ᵥ v)) :
    WalkOK (companionAt B' σ) a b Γ0 ∧ WalkOK (companionAt B' σ) b a Γ0 ∧
      (WalkReaches B' σ a b Γ0 ∨ WalkReaches B' σ b a Γ0) := by
  have hstdset : {x : ℤ × Fin n | D.uT sd x < u1} = {x | x.1 ≤ 0} := by ext x; exact hstd x
  have hOK : ∀ {a0 b0 a' b' : Fin n → ℝ} {c1 c2 : ℝ}, 0 < c1 → 0 < c2 →
      (∀ v, ev a' v = c1 * ev a0 (L *ᵥ v)) → (∀ v, ev b' v = c2 * ev b0 (L *ᵥ v)) →
      (∀ Γ1, Relation.ReflTransGen (WalkStep (cartan B) a0 b0) (fun i => L *ᵥ Γ0 i) Γ1 →
        ∃ S', D.WState sd Γ1 S') →
      (∀ Γ1 S', D.WState sd Γ1 S' → ∃ j, ev b0 (Γ1 j) < 0) →
      WalkOK (companionAt B' σ) a' b' Γ0 := by
    intro a0 b0 a' b' c1 c2 h1 h2 ha' hb' hreach hexit Γ hΓ
    obtain ⟨S', hS'⟩ := hreach _ (frame_reach hiso h1 h2 ha' hb' hΓ)
    refine ⟨gramOK_of_slice hgram (D.wstate_slice sd hskew hup hconn hwild hS'), ?_⟩
    obtain ⟨Γ1', hs⟩ := walkStep_exists (S := cartan B) (a := a0) (hexit _ _ hS')
    obtain ⟨Γ', hs', -⟩ := walkStep_lift hiso h1 h2 ha' hb' hs
    exact ⟨Γ', hs'⟩
  have hReach : ∀ {a0 b0 a' b' : Fin n → ℝ} {c1 c2 : ℝ}, 0 < c1 → 0 < c2 →
      (∀ v, ev a' v = c1 * ev a0 (L *ᵥ v)) → (∀ v, ev b' v = c2 * ev b0 (L *ᵥ v)) →
      (∃ N : ℕ, ∀ walk1 : ℕ → (Fin n → Vec n), walk1 0 = (fun i => L *ᵥ Γ0 i) →
        (∀ k < N, WalkStep (cartan B) a0 b0 (walk1 k) (walk1 (k + 1))) →
        D.WState sd (walk1 N) {x | D.uT sd x < u1}) →
      WalkReaches B' σ a' b' Γ0 := by
    intro a0 b0 a' b' c1 c2 h1 h2 ha' hb' ⟨N, hN⟩
    refine ⟨N, fun walk h0w hw => ?_⟩
    have hst := hN (fun k i => L *ᵥ walk k i) (by simp only [h0w])
      (fun k hk => walkStep_map hiso h1 h2 ha' hb' (hw k hk))
    rw [hstdset] at hst
    obtain ⟨π, hπ⟩ := D.wstate_standard sd hskew hup hst
    exact ⟨π, hcert π (walk N) hπ⟩
  refine ⟨hOK hca hcb ha hb (fun Γ1 h => D.walk_inc_reach sd hskew hup hconn hwild i0 h0 h)
      (fun Γ1 S' h => D.wstate_exit_inc sd hskew hup hconn hwild h),
    hOK hcb hca hb ha (fun Γ1 h => D.walk_dec_reach sd hskew hup hconn hwild i0 h0 h)
      (fun Γ1 S' h => D.wstate_exit_dec sd hskew hup hconn hwild h), ?_⟩
  rcases le_or_gt u0 u1 with h01 | h10
  · left
    exact hReach hca hcb ha hb (D.walk_inc_reaches sd hskew hup hconn hwild i0 hu0 h01 h0)
  · right
    exact hReach hcb hca hb ha (D.walk_dec_reaches sd hskew hup hconn hwild i0 hu1 h10.le h0)

include D in
/-- **Theorem B′** (writeup Theorem `walk`): completeness of the axis walk for quivers mutation
equivalent to a connected wild acyclic quiver `B` (the `Q₀` of the writeup). -/
theorem theoremBp {B' : Mat n} (hskew0 : IsSkew B) (hup0 : UpperLabelled B)
    (hconn0 : IsConnected B) (hwild0 : IsWild B) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B = relabel π B') (sd0 : SpectralData B) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple).charpoly = (coxeter B).charpoly ∧
      ∀ (lp lm x0 : Fin n → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B' σ) x0 z) → 0 < chiR (companionAt B' σ) x0 x0 →
        ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
          (∀ chain : ℕ → (Fin n → Vec n),
            chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
            ¬ ∀ k, DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
              (chain k) (chain (k + 1))) ∧
          ∀ Γ0, Relation.ReflTransGen
              (DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
              (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ0 →
            (∀ Γ', ¬ DStep (companionAt B' σ + (companionAt B' σ)ᵀ)
              ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ0 Γ') →
            WalkOK (companionAt B' σ) lp lm Γ0 ∧ WalkOK (companionAt B' σ) lm lp Γ0 ∧
              (WalkReaches B' σ lp lm Γ0 ∨ WalkReaches B' σ lm lp Γ0) := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd0⟩⟩
  -- a generic `u*` for `Q₀`
  set S0 : Finset ℚ := (Finset.range (n + 1)).image (fun k : ℕ => ((k : ℚ) + 1))
  have hS0card : S0.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have hS0pos : ∀ s ∈ S0, 0 < s := by
    intro s hs; simp only [S0, Finset.mem_image] at hs; obtain ⟨k, -, rfl⟩ := hs; positivity
  obtain ⟨s0, hs0S, hs0gen⟩ := D.exists_generic_s hskew0 hup0 sd0 one_pos S0 hS0card hS0pos
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hS0pos s0 hs0S
  have hustar : (0 : ℝ) < 1 / (s0 : ℝ) ^ 2 := by positivity
  -- the slice chamber at `u*` and its quiver `Q₁`
  obtain ⟨k, -, -, w, σs, hw, hPos, hG1, hG2, ksQ, πQ, hmut⟩ :=
    D.slicechamber hskew0 hup0 hconn0 hwild0 sd0 hustar i0 hs0gen
  set G := (colMat fun a => w *ᵥ simple (σs a))ᵀ * companion B *
    colMat fun a => w *ᵥ simple (σs a) with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn0 hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox01 : coxeter B * (colMat fun a => w *ᵥ simple (σs a)) =
      (colMat fun a => w *ᵥ simple (σs a)) * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew0 hup0, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp01 := charpoly_eq_of_conj hdetP hcox01
  have hpoly01 := coxPoly_eq_of_charpoly hcp01 ℂ
  have hQwild := isWild_of_coxPoly_eq hpoly01 hwild0
  obtain ⟨sd1⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  obtain ⟨D1⟩ := derivedModel_nonempty hQskew hQup hQconn hQwild
  have hρ01 : sd0.ρ = sd1.ρ := rho_eq_of_coxPoly_eq hpoly01 sd0 sd1
  obtain ⟨u1, hu1, hu1std⟩ := standard_axis hskew0 hup0 sd0 hw hustar hPos
    (fun a => colMat_mulVec_simple _ a) rfl hG1 hG2 D1 sd1
  -- `B'` is in the mutation class of `Q₁`
  obtain ⟨ks1, π1, hks1⟩ := (MutEquiv.symm ⟨_, _, hmut⟩).trans (⟨ks, π, hks⟩ : MutEquiv B B')
  -- the seed order of a seed of `Q₁` with exchange matrix `B'`
  have htB : (seedOf (quiverOfGram G) ks1).B = relabel π1 B' := by rw [seedOf_B, hks1]
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hQskew hQup ks1
  set σ := σ0.trans π1
  have hU : companionAt (seedOf (quiverOfGram G) ks1).B σ0 = companionAt B' σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B' σ
  set wv : Fin n → Vec n := fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a)
  set L := colMat wv
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion (quiverOfGram G) * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter (quiverOfGram G) * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hQskew hQup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B).charpoly := by
    rw [hcp01]; exact (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨σ, hcharp, fun lp lm x0 hlp hlm hx0 hpos S hS hSpos => ?_⟩
  rw [hρ01] at hlp hlm
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    D1.transport hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  -- a generic value of `s` for `Q₁`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  obtain ⟨s, hsS, hsgen⟩ := D1.exists_generic_s hQskew hQup sd1 hA S hS hSpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  obtain ⟨hu, hψ⟩ := transport_axis sd1 hκ hlp' hlm' hs0
  have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
    simp only [A]; field_simp
  rw [huA] at hu hψ
  refine ⟨s, hsS, ?_⟩
  set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
  set u0 := A / (s : ℝ) ^ 2
  have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd1 u0) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  have hroots : ∀ a, IsRealRoot (cartan (quiverOfGram G)) (L *ᵥ simple a) := fun a => by
    rw [colMat_mulVec_simple]; exact hroot0 a
  have hgenL : ∀ k, IsWgen (cartan (quiverOfGram G)) (fun a => L *ᵥ simple a)
      (reflMat (cartan (quiverOfGram G)) (simple k)) := by
    intro k
    obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => L *ᵥ simple a) = fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a) := by
      funext a; exact colMat_mulVec_simple wv a
    rw [this]; exact isWgen_of_list l
  have hiso : Lᵀ * cartan (quiverOfGram G) * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hQskew hQup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  -- the certificate at the standard chamber
  have hcert : ∀ (π' : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n),
      (∀ a, L *ᵥ Γ (π' a) = simple a) → CertifyOK0 B' σ π' Γ := by
    intro π' Γ hΓ
    have hLC : L * colMat (Γ ∘ π') = 1 := by
      have hc : L * colMat (Γ ∘ π') = colMat fun a => L *ᵥ Γ (π' a) := by
        ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
      rw [hc]
      ext r c; simp only [hΓ, colMat, simple, Matrix.of_apply, Pi.single_apply, one_apply]
    have hCL : colMat (Γ ∘ π') * L = 1 := mul_eq_one_comm.1 hLC
    refine ⟨1, wv, Or.inl rfl, fun k => ?_, fun k => realRoot_ne_zero hQskew (hroot0 k),
      fun k => realRoot_nonneg_or_nonpos _ hQskew (hroot0 k), ?_⟩
    · rw [one_smul, ← colMat_mulVec_simple wv k, mulVec_mulVec, hCL, one_mulVec]
    · have := hst0; rw [hU] at this; exact this
  -- the Perron functionals of `Q₁` along `L`
  have hevp : ∀ v, ev lp v = κp * ev (ellP sd1) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, hlp', toReal_mulVec, ev_eq_dotProduct]
  have hevm : ∀ v, ev lm v = (-κm) * ev (qF sd1) (L *ᵥ v) := by
    intro v
    rw [ev_eq_dotProduct, hlm', toReal_mulVec, ev_eq_dotProduct, qF, neg_dotProduct]; ring
  have hgen' : ∀ x, D1.uT sd1 x ≠ u0 := hsgen
  -- the start of the walk is the axis chamber at `u₀`
  have hstart : ∀ Γ1 : Fin n → Vec n, (∃ (w0 : Mat n) (τ0 : Equiv.Perm (Fin n)),
      IsW (cartan (quiverOfGram G)) w0 ∧ PosSys (quiverOfGram G) (phiU sd1 u0) = WPos (quiverOfGram G) w0 ∧
        ∀ i, L *ᵥ Γ1 i = w0 *ᵥ simple (τ0 i)) →
      D1.WState sd1 (fun i => L *ᵥ Γ1 i) {x | D1.uT sd1 x < u0} := by
    rintro Γ1 ⟨w0, τ0, hw0, hP0, hLΓ⟩
    refine ⟨⟨u0, hu, ∅, by simp, by ext x; simp [SJ]⟩, w0, τ0, hw0, ?_, hLΓ⟩
    rw [← hP0, D1.posSys_phiU_pset sd1 hQskew hQup hQconn hQwild hu i0 hgen']
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `κ₊ < 0`: run the descent for `-ψ` and negate
    have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd1 u0) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψv]; ring
    have hη : 0 < -((s : ℝ) * κp) := by nlinarith
    obtain ⟨hterm, -⟩ := D1.prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
      hgenL hη hu hgen' hψ'
    have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
      intro a; rw [hψv]
      exact mul_ne_zero (mul_ne_zero hs0.ne' hκp)
        (D1.phiU_generic hQskew hQup hQconn hQwild sd1 hu i0 hgen' _ (hroots a))
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hΓterm => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
          (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
        rw [← hΓ0]
        clear hΓterm
        induction hreach with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
      have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := dstep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      have h0 := hstart _ (D1.prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
        hroots hgenL hη hu hgen' hψ' hreach' hterm')
      have hevp' : ∀ v, ev (-lp) v = (-κp) * ev (ellP sd1) (L *ᵥ v) := by
        intro v; rw [ev_neg_fun, hevp]; ring
      have hevm' : ∀ v, ev (-lm) v = κm * ev (qF sd1) (L *ᵥ v) := by
        intro v; rw [ev_neg_fun, hevm]; ring
      have hκm : 0 < κm := by nlinarith
      obtain ⟨h1, h2, h3⟩ := D1.walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert
        hu hu1 hu1std h0 (by linarith : 0 < -κp) hκm hevp' hevm'
      refine ⟨h1.of_neg, h2.of_neg, ?_⟩
      rcases h3 with h | h
      · exact Or.inl h.of_neg
      · exact Or.inr h.of_neg
  · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
    obtain ⟨hterm, -⟩ := D1.prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
      hgenL hη hu hgen' hψv
    refine ⟨hterm, fun Γ hreach hΓterm => ?_⟩
    have h0 := hstart _ (D1.prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
      hroots hgenL hη hu hgen' hψv hreach hΓterm)
    have hκm : 0 < -κm := by nlinarith
    exact D1.walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert hu hu1 hu1std h0
      hposκ hκm hevp hevm


/-- The outcome of Theorem B′ at the value `s`: the descent terminates, and every terminal basis
walks to a certificate. -/
def BpGood (B' : Mat n) (σ : Equiv.Perm (Fin n)) (lp lm : Fin n → ℝ) (s : ℚ) : Prop :=
  (∀ chain : ℕ → (Fin n → Vec n),
    chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
    ¬ ∀ k, DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
      (chain k) (chain (k + 1))) ∧
  ∀ Γ0, Relation.ReflTransGen
      (DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
      (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ0 →
    (∀ Γ', ¬ DStep (companionAt B' σ + (companionAt B' σ)ᵀ)
      ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ0 Γ') →
    WalkOK (companionAt B' σ) lp lm Γ0 ∧ WalkOK (companionAt B' σ) lm lp Γ0 ∧
      (WalkReaches B' σ lp lm Γ0 ∨ WalkReaches B' σ lm lp Γ0)

open Classical in
include D in
/-- **Lemma `reject`**: at a seed order of a slice-quiver seed, at most `n` positive rationals `s`
are bad (the descent does not terminate, or a terminal basis does not walk to a certificate). -/
theorem theoremBp_reject {B' : Mat n} (hskew0 : IsSkew B) (hup0 : UpperLabelled B)
    (hconn0 : IsConnected B) (hwild0 : IsWild B) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B = relabel π B') (sd0 : SpectralData B) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple).charpoly = (coxeter B).charpoly ∧
      ∀ (lp lm x0 : Fin n → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B' σ) x0 z) → 0 < chiR (companionAt B' σ) x0 x0 →
        ∀ S : Finset ℚ, (∀ s ∈ S, 0 < s) →
          (S.filter fun s => ¬ BpGood B' σ lp lm s).card ≤ n := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd0⟩⟩
  -- a generic `u*` for `Q₀`
  set S0 : Finset ℚ := (Finset.range (n + 1)).image (fun k : ℕ => ((k : ℚ) + 1))
  have hS0card : S0.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have hS0pos : ∀ s ∈ S0, 0 < s := by
    intro s hs; simp only [S0, Finset.mem_image] at hs; obtain ⟨k, -, rfl⟩ := hs; positivity
  obtain ⟨s0, hs0S, hs0gen⟩ := D.exists_generic_s hskew0 hup0 sd0 one_pos S0 hS0card hS0pos
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hS0pos s0 hs0S
  have hustar : (0 : ℝ) < 1 / (s0 : ℝ) ^ 2 := by positivity
  -- the slice chamber at `u*` and its quiver `Q₁`
  obtain ⟨k, -, -, w, σs, hw, hPos, hG1, hG2, ksQ, πQ, hmut⟩ :=
    D.slicechamber hskew0 hup0 hconn0 hwild0 sd0 hustar i0 hs0gen
  set G := (colMat fun a => w *ᵥ simple (σs a))ᵀ * companion B *
    colMat fun a => w *ᵥ simple (σs a) with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn0 hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox01 : coxeter B * (colMat fun a => w *ᵥ simple (σs a)) =
      (colMat fun a => w *ᵥ simple (σs a)) * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew0 hup0, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp01 := charpoly_eq_of_conj hdetP hcox01
  have hpoly01 := coxPoly_eq_of_charpoly hcp01 ℂ
  have hQwild := isWild_of_coxPoly_eq hpoly01 hwild0
  obtain ⟨sd1⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  obtain ⟨D1⟩ := derivedModel_nonempty hQskew hQup hQconn hQwild
  have hρ01 : sd0.ρ = sd1.ρ := rho_eq_of_coxPoly_eq hpoly01 sd0 sd1
  obtain ⟨u1, hu1, hu1std⟩ := standard_axis hskew0 hup0 sd0 hw hustar hPos
    (fun a => colMat_mulVec_simple _ a) rfl hG1 hG2 D1 sd1
  -- `B'` is in the mutation class of `Q₁`
  obtain ⟨ks1, π1, hks1⟩ := (MutEquiv.symm ⟨_, _, hmut⟩).trans (⟨ks, π, hks⟩ : MutEquiv B B')
  -- the seed order of a seed of `Q₁` with exchange matrix `B'`
  have htB : (seedOf (quiverOfGram G) ks1).B = relabel π1 B' := by rw [seedOf_B, hks1]
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hQskew hQup ks1
  set σ := σ0.trans π1
  have hU : companionAt (seedOf (quiverOfGram G) ks1).B σ0 = companionAt B' σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B' σ
  set wv : Fin n → Vec n := fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a)
  set L := colMat wv
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion (quiverOfGram G) * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter (quiverOfGram G) * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hQskew hQup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B).charpoly := by
    rw [hcp01]; exact (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨σ, hcharp, fun lp lm x0 hlp hlm hx0 hpos S hSpos => ?_⟩
  rw [hρ01] at hlp hlm
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    D1.transport hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  -- a generic value of `s` for `Q₁`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  have hgood : ∀ s ∈ S, (∀ x : ℤ × Fin n, D1.uT sd1 x ≠ A / ((s : ℝ) ^ 2)) →
      BpGood B' σ lp lm s := by
    intro s hsS hsgen
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
    obtain ⟨hu, hψ⟩ := transport_axis sd1 hκ hlp' hlm' hs0
    have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
      simp only [A]; field_simp
    rw [huA] at hu hψ
    unfold BpGood
    set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
    set u0 := A / (s : ℝ) ^ 2
    have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd1 u0) (L *ᵥ v) := by
      intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
    have hroots : ∀ a, IsRealRoot (cartan (quiverOfGram G)) (L *ᵥ simple a) := fun a => by
      rw [colMat_mulVec_simple]; exact hroot0 a
    have hgenL : ∀ k, IsWgen (cartan (quiverOfGram G)) (fun a => L *ᵥ simple a)
        (reflMat (cartan (quiverOfGram G)) (simple k)) := by
      intro k
      obtain ⟨l, hl⟩ := hgen0 k
      rw [hl]
      have : (fun a => L *ᵥ simple a) = fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a) := by
        funext a; exact colMat_mulVec_simple wv a
      rw [this]; exact isWgen_of_list l
    have hiso : Lᵀ * cartan (quiverOfGram G) * L = U + Uᵀ := by
      rw [cartan_eq_companion_add hQskew hQup, Matrix.mul_add, Matrix.add_mul, hgram]
      congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
    -- the certificate at the standard chamber
    have hcert : ∀ (π' : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n),
        (∀ a, L *ᵥ Γ (π' a) = simple a) → CertifyOK0 B' σ π' Γ := by
      intro π' Γ hΓ
      have hLC : L * colMat (Γ ∘ π') = 1 := by
        have hc : L * colMat (Γ ∘ π') = colMat fun a => L *ᵥ Γ (π' a) := by
          ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
        rw [hc]
        ext r c; simp only [hΓ, colMat, simple, Matrix.of_apply, Pi.single_apply, one_apply]
      have hCL : colMat (Γ ∘ π') * L = 1 := mul_eq_one_comm.1 hLC
      refine ⟨1, wv, Or.inl rfl, fun k => ?_, fun k => realRoot_ne_zero hQskew (hroot0 k),
        fun k => realRoot_nonneg_or_nonpos _ hQskew (hroot0 k), ?_⟩
      · rw [one_smul, ← colMat_mulVec_simple wv k, mulVec_mulVec, hCL, one_mulVec]
      · have := hst0; rw [hU] at this; exact this
    -- the Perron functionals of `Q₁` along `L`
    have hevp : ∀ v, ev lp v = κp * ev (ellP sd1) (L *ᵥ v) := by
      intro v; rw [ev_eq_dotProduct, hlp', toReal_mulVec, ev_eq_dotProduct]
    have hevm : ∀ v, ev lm v = (-κm) * ev (qF sd1) (L *ᵥ v) := by
      intro v
      rw [ev_eq_dotProduct, hlm', toReal_mulVec, ev_eq_dotProduct, qF, neg_dotProduct]; ring
    have hgen' : ∀ x, D1.uT sd1 x ≠ u0 := hsgen
    -- the start of the walk is the axis chamber at `u₀`
    have hstart : ∀ Γ1 : Fin n → Vec n, (∃ (w0 : Mat n) (τ0 : Equiv.Perm (Fin n)),
        IsW (cartan (quiverOfGram G)) w0 ∧ PosSys (quiverOfGram G) (phiU sd1 u0) = WPos (quiverOfGram G) w0 ∧
          ∀ i, L *ᵥ Γ1 i = w0 *ᵥ simple (τ0 i)) →
        D1.WState sd1 (fun i => L *ᵥ Γ1 i) {x | D1.uT sd1 x < u0} := by
      rintro Γ1 ⟨w0, τ0, hw0, hP0, hLΓ⟩
      refine ⟨⟨u0, hu, ∅, by simp, by ext x; simp [SJ]⟩, w0, τ0, hw0, ?_, hLΓ⟩
      rw [← hP0, D1.posSys_phiU_pset sd1 hQskew hQup hQconn hQwild hu i0 hgen']
    rcases lt_or_gt_of_ne hκp with hneg | hposκ
    · -- `κ₊ < 0`: run the descent for `-ψ` and negate
      have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd1 u0) (L *ᵥ v) := by
        intro v; rw [ev_neg_fun, hψv]; ring
      have hη : 0 < -((s : ℝ) * κp) := by nlinarith
      obtain ⟨hterm, -⟩ := D1.prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
        hgenL hη hu hgen' hψ'
      have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
        intro a; rw [hψv]
        exact mul_ne_zero (mul_ne_zero hs0.ne' hκp)
          (D1.phiU_generic hQskew hQup hQconn hQwild sd1 hu i0 hgen' _ (hroots a))
      have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
        funext a
        unfold normPos
        rw [ev_neg_fun]
        rcases lt_or_gt_of_ne (hψe a) with h | h
        · rw [if_pos h, if_neg (by linarith), neg_neg]
        · rw [if_neg (by linarith), if_pos (by linarith)]
      refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hΓterm => ?_⟩
      · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
        rw [← hΓ0]; funext a; simp [h0]
      · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
            (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
          rw [← hΓ0]
          clear hΓterm
          induction hreach with
          | refl => exact .refl
          | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
        have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
          intro Γ' h
          have := dstep_neg h
          simp only [neg_neg] at this
          exact hΓterm _ this
        have h0 := hstart _ (D1.prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
          hroots hgenL hη hu hgen' hψ' hreach' hterm')
        have hevp' : ∀ v, ev (-lp) v = (-κp) * ev (ellP sd1) (L *ᵥ v) := by
          intro v; rw [ev_neg_fun, hevp]; ring
        have hevm' : ∀ v, ev (-lm) v = κm * ev (qF sd1) (L *ᵥ v) := by
          intro v; rw [ev_neg_fun, hevm]; ring
        have hκm : 0 < κm := by nlinarith
        obtain ⟨h1, h2, h3⟩ := D1.walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert
          hu hu1 hu1std h0 (by linarith : 0 < -κp) hκm hevp' hevm'
        refine ⟨h1.of_neg, h2.of_neg, ?_⟩
        rcases h3 with h | h
        · exact Or.inl h.of_neg
        · exact Or.inr h.of_neg
    · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
      obtain ⟨hterm, -⟩ := D1.prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
        hgenL hη hu hgen' hψv
      refine ⟨hterm, fun Γ hreach hΓterm => ?_⟩
      have h0 := hstart _ (D1.prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
        hroots hgenL hη hu hgen' hψv hreach hΓterm)
      have hκm : 0 < -κm := by nlinarith
      exact D1.walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert hu hu1 hu1std h0
        hposκ hκm hevp hevm
  classical
  refine le_trans (Finset.card_le_card ?_) (D1.card_nongeneric_le hQskew hQup sd1 hA S hSpos)
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  refine ⟨hs.1, ?_⟩
  by_contra hng
  push Not at hng
  exact hs.2 (hgood s hs.1 hng)

end DerivedModel

end QuiverMutation
