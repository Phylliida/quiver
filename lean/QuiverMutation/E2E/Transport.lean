import QuiverMutation.E2E.Strategy

/-!
# E2E-LINN, part 2: transport of the generic strategy along a frame change

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §1, step 2. Let `L` be an integer matrix with `Lᵀ A L = A'`, `ev ψ = ev φ ∘ L`
and `L *ᵥ ·` injective (a frame change with `η = 1`). Then every ingredient of the generic strategy commutes with
`Γ ↦ L ∘ Γ` (`trC L`), and

* `gstep_tr_iff : GStep A' ψ hmin c c' ↔ GStep A φ hmin (trC L c) (trC L c')`,
* `gcounted_tr_iff`: the same for counted steps.

In the application `A = cartan B₀` (target frame), `A' = U + Uᵀ` (input frame), `L` the transport matrix and
`φ = η • φ_u`.
-/

namespace QuiverMutation.E2E

open Matrix Kac Accel Finset LinN

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- A tuple carried along `L`. -/
def tr (L : Mat n) (Γ : Fin n → Vec n) : Fin n → Vec n := fun i => L *ᵥ Γ i

@[simp] lemma tr_apply (L : Mat n) (Γ : Fin n → Vec n) (i : Fin n) : tr L Γ i = L *ᵥ Γ i := rfl

lemma tr_update (L : Mat n) (Γ : Fin n → Vec n) (i : Fin n) (v : Vec n) :
    tr L (Function.update Γ i v) = Function.update (tr L Γ) i (L *ᵥ v) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma bil_mulVec (A L : Mat n) (x y : Vec n) : bil A (L *ᵥ x) (L *ᵥ y) = bil (Lᵀ * A * L) x y := by
  simp only [bil, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- A raw configuration carried along `L`. -/
def trC (L : Mat n) (c : GCfg n) : GCfg n := ⟨tr L c.st, c.cur, c.I, c.bat, c.rst, c.aff⟩

@[simp] lemma trC_st (L : Mat n) (c : GCfg n) : (trC L c).st = tr L c.st := rfl

lemma trC_ginit (L : Mat n) (Γ : Fin n → Vec n) : trC L (ginit Γ) = ginit (tr L Γ) := rfl

lemma tr_tr (L M : Mat n) (Γ : Fin n → Vec n) : tr L (tr M Γ) = tr (L * M) Γ := by
  funext i; simp [mulVec_mulVec]

lemma tr_one (Γ : Fin n → Vec n) : tr 1 Γ = Γ := by funext i; simp

lemma trC_trC (L M : Mat n) (c : GCfg n) : trC L (trC M c) = trC (L * M) c := by
  simp only [trC, tr_tr]

lemma trC_one (c : GCfg n) : trC 1 c = c := by
  simp only [trC, tr_one]

section Transport

variable {A A' L : Mat n} {φ ψ : Fin n → ℝ} (hmin : ℝ)
  (hgram : Lᵀ * A * L = A') (hfn : ∀ v, ev ψ v = ev φ (L *ᵥ v))

include hgram in
lemma gpr_tr (Γ : Fin n → Vec n) : gpr A (tr L Γ) = gpr A' Γ := by
  funext i j; simp only [gpr, tr_apply, bil_mulVec, hgram]

include hgram in
lemma bil_tr (x y : Vec n) : bil A (L *ᵥ x) (L *ᵥ y) = bil A' x y := by
  rw [bil_mulVec, hgram]

include hfn in
lemma ev_tr (Γ : Fin n → Vec n) (k : Fin n) : ev φ (tr L Γ k) = ev ψ (Γ k) := by
  rw [tr_apply, hfn]

include hfn in
lemma gbin_tr (Γ : Fin n → Vec n) : gbin φ hmin (tr L Γ) = gbin ψ hmin Γ := by
  funext k; simp only [gbin, ev_tr hfn]

include hgram hfn

lemma gBad_tr (Γ : Fin n → Vec n) (k : Fin n) : GBad A φ hmin (tr L Γ) k ↔ GBad A' ψ hmin Γ k := by
  simp only [GBad, gbin_tr hmin hfn, gpr_tr hgram]

lemma gWBad_tr (Γ : Fin n → Vec n) (k : Fin n) : GWBad A φ hmin (tr L Γ) k ↔ GWBad A' ψ hmin Γ k := by
  simp only [GWBad, gbin_tr hmin hfn, gpr_tr hgram]

lemma gClean_tr (Γ : Fin n → Vec n) (b : ℤ) : GClean A φ hmin (tr L Γ) b ↔ GClean A' ψ hmin Γ b := by
  simp only [GClean, gbin_tr hmin hfn, gBad_tr hmin hgram hfn, gWBad_tr hmin hgram hfn]

lemma gFoldRoot_tr (Γ : Fin n → Vec n) (y : Fin n) :
    GFoldRoot A φ hmin (tr L Γ) y ↔ GFoldRoot A' ψ hmin Γ y := by
  simp only [GFoldRoot, gbin_tr hmin hfn, gBad_tr hmin hgram hfn, gClean_tr hmin hgram hfn]

lemma gBlocked_tr (Γ : Fin n → Vec n) (y σ : Fin n) :
    GBlocked A φ hmin (tr L Γ) y σ ↔ GBlocked A' ψ hmin Γ y σ := by
  simp only [GBlocked, gbin_tr hmin hfn, gpr_tr hgram, ev_tr hfn]

omit hgram in
lemma glow_tr (Γ : Fin n → Vec n) (y : Fin n) : glow φ hmin (tr L Γ) y = glow ψ hmin Γ y := by
  simp only [glow, gbin_tr hmin hfn]

omit hgram hmin in
lemma normPos_tr (v : Vec n) : L *ᵥ normPos ψ v = normPos φ (L *ᵥ v) := by
  unfold normPos
  rw [← hfn]
  split_ifs <;> simp [mulVec_neg]

omit hgram hmin in
lemma divK_tr (x y : Vec n) : divK φ (L *ᵥ x) (L *ᵥ y) = divK ψ x y := by
  unfold divK
  rw [← mulVec_sub, ← hfn, ← hfn]

omit hmin in
lemma gmacroNew_tr (x y : Vec n) :
    gmacroNew A φ (L *ᵥ x) (L *ᵥ y) = Prod.map (L *ᵥ ·) (L *ᵥ ·) (gmacroNew A' ψ x y) := by
  unfold gmacroNew
  rw [bil_tr hgram, ← hfn, ← hfn, divK_tr hfn]
  split_ifs
  · simp only [Prod.map, mulVec_sub, mulVec_smul]
  · simp only [Prod.map, ← mulVec_smul, ← mulVec_sub, normPos_tr hfn]

omit hmin in
lemma gIsThick_tr (x y : Vec n) : GIsThick A φ (L *ᵥ x) (L *ᵥ y) ↔ GIsThick A' ψ x y := by
  unfold GIsThick
  rw [gmacroNew_tr hgram hfn, Prod.map_fst, Prod.map_snd, ← hfn, ← hfn, ← hfn, ← hfn]

omit hmin in
lemma gmoveV_tr (Γ : Fin n → Vec n) (i j : Fin n) :
    gmoveV A φ (tr L Γ) i j = tr L (gmoveV A' ψ Γ i j) := by
  unfold gmoveV
  rw [tr_update, tr_update, tr_apply, tr_apply, gmacroNew_tr hgram hfn]
  rfl

omit hfn hmin in
lemma gfireV_tr (Γ : Fin n → Vec n) (y σ : Fin n) : gfireV A (tr L Γ) y σ = tr L (gfireV A' Γ y σ) := by
  unfold gfireV
  rw [tr_update, gpr_tr hgram, tr_apply, tr_apply, mulVec_sub, mulVec_smul]

lemma gAS_tr (Γ : Fin n → Vec n) (y : Fin n) : gAS A φ hmin (tr L Γ) y = gAS A' ψ hmin Γ y := by
  funext i j; simp only [gAS, glow_tr hmin hfn, gpr_tr hgram]

lemma gpS_tr (Γ : Fin n → Vec n) (y : Fin n) : gpS A φ hmin (tr L Γ) y = gpS A' ψ hmin Γ y := by
  funext σ; simp only [gpS, glow_tr hmin hfn, gpr_tr hgram]

omit hgram in
lemma ghαS_tr (Γ : Fin n → Vec n) (y : Fin n) : ghαS φ hmin (tr L Γ) y = ghαS ψ hmin Γ y := by
  funext σ; simp only [ghαS, glow_tr hmin hfn, ev_tr hfn]

lemma gview_tr (c : GCfg n) (y : Fin n) : gview A φ hmin (trC L c) y = gview A' ψ hmin c y := by
  simp only [gview, gpS_tr hmin hgram hfn, ev_tr hfn, trC]

lemma gfresh_tr (c : GCfg n) (y : Fin n) : gfresh A φ hmin (trC L c) y = gfresh A' ψ hmin c y := by
  simp only [gfresh, trC_st, gpS_tr hmin hgram hfn, ev_tr hfn]

lemma gbcfg_tr (c : GCfg n) (y : Fin n) : gbcfg A φ hmin (trC L c) y = gbcfg A' ψ hmin c y := by
  unfold gbcfg
  rw [gview_tr hmin hgram hfn, gfresh_tr hmin hgram hfn, trC_st, gAS_tr hmin hgram hfn]
  rfl

omit hgram hfn in
lemma gCleared_tr (c : GCfg n) : GCleared (trC L c) ↔ GCleared c := Iff.rfl

variable (hinj : Function.Injective (L *ᵥ · : Vec n → Vec n))
include hinj

omit hgram hfn hmin in
lemma tr_inj {Γ Γ' : Fin n → Vec n} : tr L Γ = tr L Γ' ↔ Γ = Γ' :=
  ⟨fun h => funext fun i => hinj (congrFun h i), fun h => h ▸ rfl⟩

lemma gfoldStep_tr_iff (c c' : GCfg n) (y : Fin n) (k : Kind) (σ : Fin n) :
    GFoldStep A φ hmin (trC L c) (trC L c') y k σ ↔ GFoldStep A' ψ hmin c c' y k σ := by
  unfold GFoldStep
  simp only [trC_st, gFoldRoot_tr hmin hgram hfn, gBlocked_tr hmin hgram hfn, gAS_tr hmin hgram hfn,
    ghαS_tr hmin hfn, gbcfg_tr hmin hgram hfn, gfireV_tr hgram, tr_inj hinj, gbin_tr hmin hfn,
    gCleared_tr]
  rfl

/-- **The generic step commutes with the frame change.** -/
theorem gstep_tr_iff (c c' : GCfg n) : GStep A φ hmin (trC L c) (trC L c') ↔ GStep A' ψ hmin c c' := by
  constructor
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 =>
      refine GStep.blocked ((gFoldRoot_tr hmin hgram hfn _ _).1 h1) ((gBlocked_tr hmin hgram hfn _ _ _).1 h2)
        ((gIsThick_tr hgram hfn _ _).1 h3) ?_ h5
      rw [trC_st, trC_st, gmoveV_tr hgram hfn] at h4; exact (tr_inj hinj).1 h4
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simp only [trC_st, gbin_tr hmin hfn, gClean_tr hmin hgram hfn, gBad_tr hmin hgram hfn,
        gpr_tr hgram, ev_tr hfn] at h1 h2 h4 h5 h6
      refine GStep.within h1 h2 h3 h4 h5 h6 ((gIsThick_tr hgram hfn _ _).1 h7) ?_ h9
      rw [trC_st, trC_st, gmoveV_tr hgram hfn] at h8; exact (tr_inj hinj).1 h8
    | fold h => exact GStep.fold ((gfoldStep_tr_iff hmin hgram hfn hinj _ _ _ _ _).1 h)
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 =>
      refine GStep.blocked ((gFoldRoot_tr hmin hgram hfn _ _).2 h1) ((gBlocked_tr hmin hgram hfn _ _ _).2 h2)
        ((gIsThick_tr hgram hfn _ _).2 h3) ?_ h5
      rw [trC_st, trC_st, gmoveV_tr hgram hfn, h4]
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      refine GStep.within ?_ ?_ h3 ?_ ?_ ?_ ((gIsThick_tr hgram hfn _ _).2 h7) ?_ h9
      · simpa only [trC_st, gbin_tr hmin hfn, gClean_tr hmin hgram hfn] using h1
      · simpa only [trC_st, gbin_tr hmin hfn, gBad_tr hmin hgram hfn] using h2
      · simpa only [trC_st, gbin_tr hmin hfn] using h4
      · simpa only [trC_st, gpr_tr hgram] using h5
      · simpa only [trC_st, ev_tr hfn] using h6
      · rw [trC_st, trC_st, gmoveV_tr hgram hfn, h8]
    | fold h => exact GStep.fold ((gfoldStep_tr_iff hmin hgram hfn hinj _ _ _ _ _).2 h)

/-- **Counted steps commute with the frame change.** -/
theorem gcounted_tr_iff (c c' : GCfg n) :
    GCounted A φ hmin (trC L c) (trC L c') ↔ GCounted A' ψ hmin c c' := by
  constructor
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 =>
      refine GCounted.blocked ((gFoldRoot_tr hmin hgram hfn _ _).1 h1)
        ((gBlocked_tr hmin hgram hfn _ _ _).1 h2) ((gIsThick_tr hgram hfn _ _).1 h3) ?_ h5
      rw [trC_st, trC_st, gmoveV_tr hgram hfn] at h4; exact (tr_inj hinj).1 h4
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simp only [trC_st, gbin_tr hmin hfn, gClean_tr hmin hgram hfn, gBad_tr hmin hgram hfn,
        gpr_tr hgram, ev_tr hfn] at h1 h2 h4 h5 h6
      refine GCounted.within h1 h2 h3 h4 h5 h6 ((gIsThick_tr hgram hfn _ _).1 h7) ?_ h9
      rw [trC_st, trC_st, gmoveV_tr hgram hfn] at h8; exact (tr_inj hinj).1 h8
    | fold h hk => exact GCounted.fold ((gfoldStep_tr_iff hmin hgram hfn hinj _ _ _ _ _).1 h) hk
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 =>
      refine GCounted.blocked ((gFoldRoot_tr hmin hgram hfn _ _).2 h1)
        ((gBlocked_tr hmin hgram hfn _ _ _).2 h2) ((gIsThick_tr hgram hfn _ _).2 h3) ?_ h5
      rw [trC_st, trC_st, gmoveV_tr hgram hfn, h4]
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      refine GCounted.within ?_ ?_ h3 ?_ ?_ ?_ ((gIsThick_tr hgram hfn _ _).2 h7) ?_ h9
      · simpa only [trC_st, gbin_tr hmin hfn, gClean_tr hmin hgram hfn] using h1
      · simpa only [trC_st, gbin_tr hmin hfn, gBad_tr hmin hgram hfn] using h2
      · simpa only [trC_st, gbin_tr hmin hfn] using h4
      · simpa only [trC_st, gpr_tr hgram] using h5
      · simpa only [trC_st, ev_tr hfn] using h6
      · rw [trC_st, trC_st, gmoveV_tr hgram hfn, h8]
    | fold h hk => exact GCounted.fold ((gfoldStep_tr_iff hmin hgram hfn hinj _ _ _ _ _).2 h) hk

end Transport

end QuiverMutation.E2E
