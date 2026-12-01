import QuiverMutation.E2E.A_Ext
import QuiverMutation.E2E.Strategy

/-!
# E2E (A), task 1: an affine block of the batched strategy as one jump

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, item 3. For the generic strategy `E2E.GStep A φ hmin` (form `A`, heights
`ev φ`, bins `⌊log₂(h/h_min)⌋`):

* `GPath c c' k`: a path of `GStep` steps from `c` to `c'` with at least `k` counted (`GCounted`) steps;
* transfer lemmas: while only `y` moves and its bin is unchanged, the lower set, the fold Gram matrix, the node
  heights, cleanness and the fold root are frozen (`glow_agree`, `gAS_agree`, `ghαS_agree`, `gfoldRoot_agree`);
  a firing acts on the pairings as `UGCharge.fire` (`gpS_fire`);
* `affCont_step`: one firing inside an affine block is a `GFoldStep` of kind `affCont`;
* `affCont_chain`: a floored legal play (`A.TReach`, floor `θ = 2^b h_min`, `b` the bin of `y`) is a path of
  `affCont` steps (no counted step), ending at `endCfg` (the control is cleared iff the bin dropped);
* **`cont_spec`**: the affine jump `affJump` plus at most one boundary firing (`fixCfg`, when the play stopped at
  `h(y) = θ` exactly) is a path of `affCont` steps to a configuration from which **no `affCont` step is
  possible** (`NoCont`): the endpoint of a maximal affine continuation.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Accel Affine Finset LinN

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ)

/-! ### Paths -/

/-- A path of strategy steps from `c` to `c'` with at least `k` counted steps. -/
inductive GPath : GCfg n → GCfg n → ℕ → Prop
  | refl (c : GCfg n) : GPath c c 0
  | step {c c' c'' : GCfg n} {k : ℕ} : GStep A φ hmin c c' → GPath c' c'' k → GPath c c'' k
  | cstep {c c' c'' : GCfg n} {k : ℕ} : GStep A φ hmin c c' → GCounted A φ hmin c c' → GPath c' c'' k →
      GPath c c'' (k + 1)

variable {A φ hmin}

lemma GPath.trans {c c' c'' : GCfg n} {k k' : ℕ} (h : GPath A φ hmin c c' k) (h' : GPath A φ hmin c' c'' k') :
    GPath A φ hmin c c'' (k + k') := by
  induction h with
  | refl => simpa using h'
  | step hs _ ih => exact .step hs (ih h')
  | cstep hs hc _ ih => rw [Nat.add_right_comm]; exact .cstep hs hc (ih h')

lemma GPath.single {c c' : GCfg n} (h : GStep A φ hmin c c') : GPath A φ hmin c c' 0 := .step h (.refl _)

lemma GPath.csingle {c c' : GCfg n} (h : GStep A φ hmin c c') (hc : GCounted A φ hmin c c') :
    GPath A φ hmin c c' 1 := .cstep h hc (.refl _)

/-! ### Frozen data while only `y` moves -/

/-- `Γ` agrees with `Γ₀` off `y`. -/
def AgreeOff (Γ Γ0 : Fin n → Vec n) (y : Fin n) : Prop := ∀ k, k ≠ y → Γ k = Γ0 k

variable {Γ Γ0 : Fin n → Vec n} {y : Fin n}

lemma gbin_agree (h : AgreeOff Γ Γ0 y) {k : Fin n} (hk : k ≠ y) : gbin φ hmin Γ k = gbin φ hmin Γ0 k := by
  unfold gbin; rw [h k hk]

lemma ne_of_mem_glow {Γ : Fin n → Vec n} {k : Fin n} (hk : k ∈ glow φ hmin Γ y) : k ≠ y := by
  rintro rfl; simp [glow] at hk

lemma mem_glow {Γ : Fin n → Vec n} {k : Fin n} : k ∈ glow φ hmin Γ y ↔ gbin φ hmin Γ k < gbin φ hmin Γ y := by
  simp [glow]

lemma glow_agree (h : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y) :
    glow φ hmin Γ y = glow φ hmin Γ0 y := by
  ext k
  simp only [mem_glow]
  by_cases hk : k = y
  · subst hk; simp [hb]
  · rw [gbin_agree h hk, hb]

lemma gpr_agree (h : AgreeOff Γ Γ0 y) {i j : Fin n} (hi : i ≠ y) (hj : j ≠ y) :
    gpr A Γ i j = gpr A Γ0 i j := by
  unfold gpr; rw [h i hi, h j hj]

lemma gAS_agree (h : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y) :
    gAS A φ hmin Γ y = gAS A φ hmin Γ0 y := by
  funext i j
  unfold gAS
  rw [glow_agree h hb]
  by_cases hij : i ∈ glow φ hmin Γ0 y ∧ j ∈ glow φ hmin Γ0 y
  · rw [if_pos hij, if_pos hij, gpr_agree h (ne_of_mem_glow hij.1) (ne_of_mem_glow hij.2)]
  · rw [if_neg hij, if_neg hij]

lemma ghαS_agree (h : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y) :
    ghαS φ hmin Γ y = ghαS φ hmin Γ0 y := by
  funext σ
  unfold ghαS
  rw [glow_agree h hb]
  split_ifs with hσ
  · rw [h σ (ne_of_mem_glow hσ)]
  · rfl

lemma gbad_agree (h : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y) {k : Fin n} (hky : k ≠ y)
    (hk : gbin φ hmin Γ0 k ≤ gbin φ hmin Γ0 y) (hbad : GBad A φ hmin Γ k) : GBad A φ hmin Γ0 k := by
  obtain ⟨j, hj, hp⟩ := hbad
  have hjy : j ≠ y := by
    rintro rfl; rw [gbin_agree h hky, hb] at hj; exact absurd hj (not_lt.2 hk)
  rw [gbin_agree h hjy, gbin_agree h hky] at hj
  exact ⟨j, hj, by rw [← gpr_agree h hky hjy]; exact hp⟩

lemma gclean_agree (h : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y)
    (hc : GClean A φ hmin Γ0 (gbin φ hmin Γ0 y)) : GClean A φ hmin Γ (gbin φ hmin Γ y) := by
  intro k hk
  have hky : k ≠ y := by rintro rfl; exact lt_irrefl _ hk
  rw [gbin_agree h hky, hb] at hk
  obtain ⟨h1, h2⟩ := hc k hk
  refine ⟨fun hbad => h1 (gbad_agree h hb hky hk.le hbad), fun ⟨j, hjk, hj, hp⟩ => h2 ⟨j, hjk, ?_, ?_⟩⟩
  · have hjy : j ≠ y := by
      rintro rfl; rw [gbin_agree h hky, hb] at hj; exact lt_irrefl _ (hj ▸ hk)
    rw [gbin_agree h hjy, gbin_agree h hky] at hj; exact hj
  · have hjy : j ≠ y := by
      rintro rfl; rw [gbin_agree h hky, hb] at hj; exact lt_irrefl _ (hj ▸ hk)
    rw [← gpr_agree h hky hjy]; exact hp

/-- **The fold root is frozen** while only `y` moves inside its bin and keeps a positive lower node. -/
lemma gfoldRoot_agree (h : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y)
    (hfr : GFoldRoot A φ hmin Γ0 y) (hpos : ∃ σ ∈ glow φ hmin Γ0 y, 0 < gpr A Γ y σ) :
    GFoldRoot A φ hmin Γ y := by
  obtain ⟨σ, hσ, hp⟩ := hpos
  refine ⟨⟨σ, ?_, hp⟩, gclean_agree h hb hfr.2.1, fun k hk hbad => ?_⟩
  · rw [← glow_agree h hb] at hσ; exact mem_glow.1 hσ
  · by_cases hky : k = y
    · rw [hky]
    · rw [gbin_agree h hky, hb] at hk
      exact hfr.2.2 k hk (gbad_agree h hb hky hk.le hbad)

lemma agree_fire (Γ : Fin n → Vec n) (y σ : Fin n) : AgreeOff (gfireV A Γ y σ) Γ y := fun k hk => by
  simp [gfireV, Function.update_of_ne hk]

lemma gfireV_self (Γ : Fin n → Vec n) (y σ : Fin n) : gfireV A Γ y σ y = Γ y - gpr A Γ y σ • Γ σ := by
  simp [gfireV]

lemma fireAt_eq_gfireV (Γ : Fin n → Vec n) (y σ : Fin n) : fireAt A Γ y σ = gfireV A Γ y σ := rfl

/-- **A firing acts on the fold pairings as `UGCharge.fire`** (symmetric form, bin of `y` unchanged). -/
lemma gpS_fire (hsym : ∀ x z : Vec n, bil A x z = bil A z x) {Γ : Fin n → Vec n} {σ : Fin n}
    (hσ : σ ∈ glow φ hmin Γ y) (hb : gbin φ hmin (gfireV A Γ y σ) y = gbin φ hmin Γ y) :
    gpS A φ hmin (gfireV A Γ y σ) y = UGCharge.fire (gAS A φ hmin Γ y) (gpS A φ hmin Γ y) σ := by
  have hlow := glow_agree (agree_fire (A := A) Γ y σ) hb
  funext τ
  unfold gpS UGCharge.fire gAS
  rw [hlow]
  by_cases hτ : τ ∈ glow φ hmin Γ y
  · have hτy : τ ≠ y := ne_of_mem_glow hτ
    simp only [hτ, hσ, and_self, if_true]
    unfold gpr
    rw [gfireV_self, show gfireV A Γ y σ τ = Γ τ by simp [gfireV, Function.update_of_ne hτy],
      bil_sub_smul_l, hsym (Γ σ) (Γ τ)]
    unfold gpr; ring
  · have hτσ : τ ≠ σ := fun e => hτ (e ▸ hσ)
    simp [hτ, hτσ]

/-! ### Bins and the floor -/

lemma le_gbin_iff (hm : 0 < hmin) {Γ : Fin n → Vec n} {k : Fin n} (h0 : 0 < ev φ (Γ k)) (b : ℕ) :
    (b : ℤ) ≤ gbin φ hmin Γ k ↔ 2 ^ b * hmin ≤ ev φ (Γ k) := by
  unfold gbin Lin28.lg
  rw [Int.le_floor, Int.cast_natCast, Real.le_logb_iff_rpow_le one_lt_two (div_pos h0 hm), Real.rpow_natCast,
    le_div_iff₀ hm]

lemma gbin_mono (hm : 0 < hmin) {Γ Γ' : Fin n → Vec n} {k k' : Fin n} (h0 : 0 < ev φ (Γ' k'))
    (hle : ev φ (Γ' k') ≤ ev φ (Γ k)) : gbin φ hmin Γ' k' ≤ gbin φ hmin Γ k :=
  Int.floor_le_floor (Lin28.lg_le_lg hm h0 hle)

lemma gbin_nonneg (hm : 0 < hmin) {Γ : Fin n → Vec n} {k : Fin n} (h : hmin ≤ ev φ (Γ k)) :
    0 ≤ gbin φ hmin Γ k := by
  have := (le_gbin_iff hm (lt_of_lt_of_le hm h) 0).2 (by simpa using h)
  simpa using this

/-- Below the bin floor `θ = 2^b h_min` the bin has dropped; at or above it (and below the old height) it is
unchanged. -/
lemma gbin_eq_iff_floor (hm : 0 < hmin) {Γ Γ' : Fin n → Vec n} {y : Fin n} (hy : hmin ≤ ev φ (Γ y))
    (h0 : 0 < ev φ (Γ' y)) (hle : ev φ (Γ' y) ≤ ev φ (Γ y)) :
    gbin φ hmin Γ' y = gbin φ hmin Γ y ↔ 2 ^ (gbin φ hmin Γ y).toNat * hmin ≤ ev φ (Γ' y) := by
  have hb0 := gbin_nonneg hm hy
  rw [← le_gbin_iff hm h0, Int.toNat_of_nonneg hb0]
  have := gbin_mono hm h0 hle
  constructor
  · intro h; rw [h]
  · intro h; omega

/-! ### One firing inside an affine block -/

lemma good_congr {M : Matrix (Fin n) (Fin n) ℤ} {d d' : BCfg (Fin n)} (h : Good M d) (hI : d'.I = d.I)
    (hB : d'.B = ∅) (hB0 : d.B = ∅) (hr : d'.rst = d.rst) (ha : d'.aff = d.aff) : Good M d' := by
  have hrst : d.rst = false := by
    by_contra hc
    have := h.rstB (by simpa using hc); rw [hB0] at this; simp at this
  refine ⟨by simp [hB], fun _ => by simp [hB], hI ▸ h.psd, fun C hC => ?_, fun hr' => ?_⟩
  · rw [ha] at hC
    obtain ⟨-, σ, hσ, hCσ, hpd⟩ := h.aff C hC
    exact ⟨hB, σ, hI ▸ hσ, hI ▸ hCσ, hpd⟩
  · rw [hr, hrst] at hr'; simp at hr'

variable (A φ hmin) in
open Classical in
/-- The configuration after a firing inside an affine block on `C`: the control is kept (the block continues
iff `C` still has a positive node) unless the bin of `y` dropped, which clears it. -/
noncomputable def contCfg (c : GCfg n) (y : Fin n) (C : Finset (Fin n)) (Γ' : Fin n → Vec n) : GCfg n :=
  if gbin φ hmin Γ' y = gbin φ hmin c.st y then
    ⟨Γ', some y, c.I, c.bat, c.rst, if ∃ τ ∈ C, 0 < gpS A φ hmin Γ' y τ then some C else none⟩
  else ⟨Γ', none, ∅, ∅, false, none⟩

@[simp] lemma contCfg_st (c : GCfg n) (C : Finset (Fin n)) (Γ' : Fin n → Vec n) :
    (contCfg A φ hmin c y C Γ').st = Γ' := by
  unfold contCfg; split_ifs <;> rfl

lemma gpS_of_mem {Γ : Fin n → Vec n} {σ : Fin n} (hσ : σ ∈ glow φ hmin Γ y) :
    gpS A φ hmin Γ y σ = gpr A Γ y σ := by unfold gpS; rw [if_pos hσ]

lemma mem_glow_of_gpS_pos {Γ : Fin n → Vec n} {σ : Fin n} (h : 0 < gpS A φ hmin Γ y σ) :
    σ ∈ glow φ hmin Γ y := by
  by_contra hc; unfold gpS at h; rw [if_neg hc] at h; exact lt_irrefl _ h

open Classical in
/-- **One firing inside an affine block is a fold step of kind `affCont`.** -/
theorem affCont_step (hsym : ∀ x z : Vec n, bil A x z = bil A z x) {c : GCfg n} {C : Finset (Fin n)}
    (hcur : c.cur = some y) (haff : c.aff = some C)
    (hgood : Good (gAS A φ hmin c.st y) (gview A φ hmin c y)) (hfr : GFoldRoot A φ hmin c.st y)
    (hnb : ∀ τ, ¬ GBlocked A φ hmin c.st y τ) {σ : Fin n} (hσC : σ ∈ C) (hσS : σ ∈ glow φ hmin c.st y)
    (hσp : 0 < gpr A c.st y σ) :
    GFoldStep A φ hmin c (contCfg A φ hmin c y C (gfireV A c.st y σ)) y .affCont σ := by
  have hpS := gpS_of_mem (A := A) hσS
  have hgN : GoodN (gAS A φ hmin c.st y) (gview A φ hmin c y) := by
    refine ⟨hgood, fun C' hC' => ?_⟩
    simp only [gview] at hC'
    rw [haff] at hC'; cases hC'
    exact ⟨σ, hσC, by simp only [gview]; rw [hpS]; exact hσp⟩
  have hbc : gbcfg A φ hmin c y = gview A φ hmin c y := by unfold gbcfg; rw [if_pos ⟨hcur, hgN⟩]
  set p := gpS A φ hmin c.st y with hp
  set d' : BCfg (Fin n) := ⟨UGCharge.fire (gAS A φ hmin c.st y) p σ,
    ev φ (c.st y) - (p σ : ℝ) * ghαS φ hmin c.st y σ, c.I, c.bat, c.rst,
    if ∃ τ ∈ C, 0 < UGCharge.fire (gAS A φ hmin c.st y) p σ τ then some C else none⟩ with hd'
  refine ⟨hfr, hnb, d', ?_, fun h => absurd h (by decide), fun _ => contCfg_st _ _ _,
    fun hb => ?_, fun hb => ?_⟩
  · rw [hbc]
    refine BStep.affCont (C := C) haff ?_ hσC (by show 0 < p σ; rw [hpS]; exact hσp) rfl rfl rfl rfl rfl
      (by rw [hd']; dsimp only; split_ifs <;> rfl)
    rintro (hall | ⟨i, hi, hle⟩)
    · have := hall σ; simp only [gview] at this; rw [← hp, hpS] at this; omega
    · simp only [gview] at hi hle
      have hiS : i ∈ glow φ hmin c.st y := mem_glow_of_gpS_pos hi
      rw [gpS_of_mem hiS] at hi hle
      unfold ghαS at hle; rw [if_pos hiS] at hle
      exact hnb i ⟨mem_glow.1 hiS, hi, hle⟩
  · rw [contCfg_st] at hb
    unfold contCfg; rw [if_pos hb]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    show (if ∃ τ ∈ C, 0 < gpS A φ hmin (gfireV A c.st y σ) y τ then some C else none) = _
    rw [gpS_fire hsym hσS hb]
  · rw [contCfg_st] at hb
    unfold contCfg; rw [if_neg hb]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### A floored play is a chain of `affCont` steps -/

variable {θ : ℝ} {S P : Finset (Fin n)}

lemma TReach.eq_of_le {Γ Γe : Fin n → Vec n} (h : TReach A φ θ S P y Γ Γe) (hle : ev φ (Γ y) ≤ θ) : Γe = Γ := by
  cases h with
  | refl => rfl
  | step σ _ hθ => exact absurd hθ (not_lt.2 hle)

lemma TReach.eq_of_nopos {Γ Γe : Fin n → Vec n} (h : TReach A φ θ S P y Γ Γe)
    (hP : ∀ σ ∈ P, posR A Γ y σ ≤ 0) : Γe = Γ := by
  cases h with
  | refl => rfl
  | step σ _ _ hσ hp => exact absurd (hP σ hσ) (not_le.2 hp)

lemma TReach.agree {Γ Γe : Fin n → Vec n} (h : TReach A φ θ S P y Γ Γe) : AgreeOff Γe Γ y := by
  induction h with
  | refl => exact fun _ _ => rfl
  | step σ _ _ _ _ _ ih =>
    intro k hk; rw [ih k hk]; exact agree_fire (A := A) _ y σ k hk

variable (A φ hmin) in
/-- The end configuration of a block continuation from `⟨Γ₀, some y, I, ∅, rst, some C⟩` at the state `Γe`. -/
noncomputable def endCfg (Γ0 : Fin n → Vec n) (y : Fin n) (I : Finset (Fin n)) (rst : Bool)
    (C : Finset (Fin n)) (Γe : Fin n → Vec n) : GCfg n :=
  contCfg A φ hmin ⟨Γ0, some y, I, ∅, rst, some C⟩ y C Γe

lemma contCfg_congr {c c' : GCfg n} (hst : gbin φ hmin c.st y = gbin φ hmin c'.st y) (hI : c.I = c'.I)
    (hB : c.bat = c'.bat) (hr : c.rst = c'.rst) (C : Finset (Fin n)) (Γ' : Fin n → Vec n) :
    contCfg A φ hmin c y C Γ' = contCfg A φ hmin c' y C Γ' := by
  unfold contCfg; rw [hst, hI, hB, hr]

/-- The data of a block continuation (the invariant of `affCont_chain`). -/
structure BlockData (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ) (Γ0 : Fin n → Vec n) (y : Fin n)
    (I : Finset (Fin n)) (rst : Bool) (C : Finset (Fin n)) : Prop where
  sym : ∀ x z : Vec n, bil A x z = bil A z x
  hm : 0 < hmin
  good : Good (gAS A φ hmin Γ0 y) ⟨gpS A φ hmin Γ0 y, ev φ (Γ0 y), I, ∅, rst, some C⟩
  fr : GFoldRoot A φ hmin Γ0 y
  hle : ∀ k, hmin ≤ ev φ (Γ0 k)

open Classical in
/-- **A floored legal play is a chain of `affCont` fold steps** (no counted step), from the block configuration
to `endCfg`. -/
theorem affCont_chain {Γ0 : Fin n → Vec n} {I : Finset (Fin n)} {rst : Bool} {C : Finset (Fin n)}
    (hd : BlockData A φ hmin Γ0 y I rst C) (hθ : θ = 2 ^ (gbin φ hmin Γ0 y).toNat * hmin)
    {Γ Γe : Fin n → Vec n}
    (htr : TReach A φ θ (glow φ hmin Γ0 y) (C.filter (· ∈ glow φ hmin Γ0 y)) y Γ Γe)
    (hag : AgreeOff Γ Γ0 y) (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y)
    (hpos : ∃ τ ∈ C, τ ∈ glow φ hmin Γ0 y ∧ 0 < gpr A Γ y τ) :
    GPath A φ hmin ⟨Γ, some y, I, ∅, rst, some C⟩ (endCfg A φ hmin Γ0 y I rst C Γe) 0 := by
  induction htr with
  | refl Γ =>
    have he : endCfg A φ hmin Γ0 y I rst C Γ = ⟨Γ, some y, I, ∅, rst, some C⟩ := by
      unfold endCfg contCfg
      rw [if_pos hb]
      obtain ⟨τ, hτC, hτS, hτp⟩ := hpos
      have hτS' : τ ∈ glow φ hmin Γ y := by rw [glow_agree hag hb]; exact hτS
      rw [if_pos ⟨τ, hτC, by rw [gpS_of_mem hτS']; exact hτp⟩]
    rw [he]; exact .refl _
  | @step Γ Γe' σ hnb hθl hσ hp htr' ih =>
    rw [mem_filter] at hσ
    obtain ⟨hσC, hσS⟩ := hσ
    have hlow := glow_agree hag hb
    have hgood : Good (gAS A φ hmin Γ y) (gview A φ hmin ⟨Γ, some y, I, ∅, rst, some C⟩ y) := by
      rw [gAS_agree hag hb]
      exact good_congr hd.good rfl rfl rfl rfl rfl
    have hfr : GFoldRoot A φ hmin Γ y := gfoldRoot_agree hag hb hd.fr ⟨σ, hσS, hp⟩
    have hnb' : ∀ τ, ¬ GBlocked A φ hmin Γ y τ := by
      rintro τ ⟨hτb, hτp, hτle⟩
      have hτS : τ ∈ glow φ hmin Γ0 y := by rw [← hlow]; exact mem_glow.2 hτb
      have := hnb τ hτS hτp
      exact absurd hτle (not_le.2 this)
    have hσS' : σ ∈ glow φ hmin Γ y := by rw [hlow]; exact hσS
    have hstep := affCont_step (c := ⟨Γ, some y, I, ∅, rst, some C⟩) hd.sym rfl rfl hgood hfr hnb' hσC hσS' hp
    have hce : contCfg A φ hmin ⟨Γ, some y, I, ∅, rst, some C⟩ y C (gfireV A Γ y σ) =
        endCfg A φ hmin Γ0 y I rst C (gfireV A Γ y σ) := by
      unfold endCfg
      exact contCfg_congr (y := y) (c := ⟨Γ, some y, I, ∅, rst, some C⟩) (c' := ⟨Γ0, some y, I, ∅, rst, some C⟩)
        hb rfl rfl rfl C _
    rw [hce] at hstep
    have hst := GStep.fold hstep
    rw [fireAt_eq_gfireV] at htr' ih
    have hag1 : AgreeOff (gfireV A Γ y σ) Γ0 y := fun k hk => by
      rw [agree_fire (A := A) Γ y σ k hk]; exact hag k hk
    have hσy : σ ≠ y := ne_of_mem_glow hσS
    have hσh : hmin ≤ ev φ (Γ σ) := by rw [hag σ hσy]; exact hd.hle σ
    have hev1 : ev φ (gfireV A Γ y σ y) = ev φ (Γ y) - posR A Γ y σ * ev φ (Γ σ) := ev_fireAt A Γ σ
    have hpl := hnb σ hσS hp
    have hpR : (0 : ℝ) < posR A Γ y σ := by exact_mod_cast hp
    have h10 : 0 < ev φ (gfireV A Γ y σ y) := by rw [hev1]; linarith
    have h1le : ev φ (gfireV A Γ y σ y) ≤ ev φ (Γ y) := by rw [hev1]; nlinarith [hd.hm]
    have hy0 : hmin ≤ ev φ (Γ y) := by
      have h1 := gbin_nonneg hd.hm (hd.hle y)
      rw [← hb] at h1
      have hθpos : 0 < θ := by rw [hθ]; have := hd.hm; positivity
      have := (le_gbin_iff (Γ := Γ) (k := y) hd.hm (by linarith) 0).1 (by simpa using h1)
      simpa using this
    have hbeq := gbin_eq_iff_floor hd.hm hy0 h10 h1le
    rw [hb, ← hθ] at hbeq
    by_cases hb1 : gbin φ hmin (gfireV A Γ y σ) y = gbin φ hmin Γ0 y
    · by_cases hpos1 : ∃ τ ∈ C, τ ∈ glow φ hmin Γ0 y ∧ 0 < gpr A (gfireV A Γ y σ) y τ
      · have he : endCfg A φ hmin Γ0 y I rst C (gfireV A Γ y σ) =
            ⟨gfireV A Γ y σ, some y, I, ∅, rst, some C⟩ := by
          unfold endCfg contCfg
          rw [if_pos hb1]
          obtain ⟨τ, hτC, hτS, hτp⟩ := hpos1
          have hτS' : τ ∈ glow φ hmin (gfireV A Γ y σ) y := by rw [glow_agree hag1 hb1]; exact hτS
          rw [if_pos ⟨τ, hτC, by rw [gpS_of_mem hτS']; exact hτp⟩]
        rw [he] at hst
        exact .step hst (ih hag1 hb1 hpos1)
      · have : Γe' = gfireV A Γ y σ := htr'.eq_of_nopos fun τ hτ => by
          rw [mem_filter] at hτ
          by_contra hc'
          exact hpos1 ⟨τ, hτ.1, hτ.2, not_le.1 hc'⟩
        rw [this]; exact .single hst
    · have hlt : ev φ (gfireV A Γ y σ y) < θ := by
        by_contra hc'; exact hb1 (hbeq.2 (not_lt.1 hc'))
      have : Γe' = gfireV A Γ y σ := htr'.eq_of_le hlt.le
      rw [this]; exact .single hst

/-! ### The continuation jump and its maximality -/

/-- **No `affCont` step** is possible from `c` (the endpoint of a maximal affine continuation). -/
def NoCont (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ) (c : GCfg n) : Prop :=
  ∀ c'' y' σ', ¬ GFoldStep A φ hmin c c'' y' .affCont σ'

lemma noCont_of_aff_none {c : GCfg n} (h : c.aff = none) : NoCont A φ hmin c := by
  rintro c'' y' σ' ⟨-, -, d', hbs, -⟩
  have haff : (gbcfg A φ hmin c y').aff = none := by
    unfold gbcfg; split_ifs <;> simp [gview, gfresh, h]
  cases hbs with
  | affCont ha => rw [haff] at ha; simp at ha

lemma noCont_of_blocked {c : GCfg n} (hcur : c.cur = some y) {τ : Fin n} (hτ : GBlocked A φ hmin c.st y τ) :
    NoCont A φ hmin c := by
  rintro c'' y' σ' ⟨-, hnb, d', hbs, -⟩
  by_cases hy : y' = y
  · subst hy; exact hnb τ hτ
  · have haff : (gbcfg A φ hmin c y').aff = none := by
      unfold gbcfg
      rw [if_neg (fun h => hy (Option.some_injective _ (h.1.symm.trans hcur)))]
      rfl
    cases hbs with
    | affCont ha => rw [haff] at ha; simp at ha

variable (A φ hmin) in
open Classical in
/-- The end of the continuation: `endCfg`, followed by one boundary firing (at the least positive node of the
play set) when the play stopped at `h(y) = θ` with the block still open and no blocked pair. -/
noncomputable def fixCfg (Γ0 : Fin n → Vec n) (y : Fin n) (I : Finset (Fin n)) (rst : Bool)
    (C : Finset (Fin n)) (P : Finset (Fin n)) (Γe : Fin n → Vec n) : GCfg n :=
  if (endCfg A φ hmin Γ0 y I rst C Γe).aff = some C ∧ NoBlk A φ (glow φ hmin Γ0 y) y Γe then
    match selC A P y Γe with
    | some σ => contCfg A φ hmin (endCfg A φ hmin Γ0 y I rst C Γe) y C (gfireV A Γe y σ)
    | none => endCfg A φ hmin Γ0 y I rst C Γe
  else endCfg A φ hmin Γ0 y I rst C Γe

lemma selC_spec' {T : Finset (Fin n)} {Γ : Fin n → Vec n} {σ : Fin n} (h : selC A T y Γ = some σ) :
    σ ∈ T ∧ 0 < posR A Γ y σ := by
  have := List.find?_some h
  simpa using this

lemma selC_none' {T : Finset (Fin n)} {Γ : Fin n → Vec n} (h : selC A T y Γ = none) :
    ∀ σ ∈ T, posR A Γ y σ ≤ 0 := by
  intro σ hσ
  have := List.find?_eq_none.1 h σ (List.mem_finRange σ)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hσ

open Classical in
/-- **The continuation jump realizes a maximal affine continuation.** From a block configuration
`⟨Γ₀, some y, I, ∅, rst, some C⟩` (fold root `y`, a positive node in `C`, the view good), with
`h_min = ev φ w / D` and `h(y) ≤ h_min 2^X`, the affine jump with floor `θ = 2^b h_min` (`b` the bin of `y`)
followed by `fixCfg` is a path of `affCont` steps (no counted step) to a configuration with no `affCont` step. -/
theorem cont_spec (O : Oracle φ) {D : ℕ} (hD : 0 < D) {w : Vec n} (hmw : hmin = ev φ w / D)
    {Γ0 : Fin n → Vec n} {I : Finset (Fin n)} {rst : Bool} {C : Finset (Fin n)}
    (hd : BlockData A φ hmin Γ0 y I rst C) (hdiag : ∀ k, bil A (Γ0 k) (Γ0 k) = 2)
    (hpos : ∃ τ ∈ C, τ ∈ glow φ hmin Γ0 y ∧ 0 < gpr A Γ0 y τ) {X : ℕ} (hX : ev φ (Γ0 y) ≤ hmin * 2 ^ X) :
    let S := glow φ hmin Γ0 y
    let P := C.filter (· ∈ glow φ hmin Γ0 y)
    let Γe := (affJump A O D ((2 : ℤ) ^ (gbin φ hmin Γ0 y).toNat • w) S y X Γ0 P).val
    GPath A φ hmin ⟨Γ0, some y, I, ∅, rst, some C⟩ (fixCfg A φ hmin Γ0 y I rst C P Γe) 0 ∧
      NoCont A φ hmin (fixCfg A φ hmin Γ0 y I rst C P Γe) := by
  intro S P Γe
  set b := (gbin φ hmin Γ0 y).toNat with hbdef
  set θ := (2 : ℝ) ^ b * hmin with hθdef
  have hm := hd.hm
  have hθw : ev φ ((2 : ℤ) ^ b • w) / D = θ := by
    rw [ev_smul, hθdef, hmw]; push_cast; ring
  have hyS : y ∉ S := fun h => ne_of_mem_glow h rfl
  have hPS : P ⊆ S := fun x hx => (mem_filter.1 hx).2
  -- the frame
  have hoff : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil A (Γ0 σ) (Γ0 τ) ≤ 0 := by
    intro σ hσ τ hτ hστ
    have hσb := mem_glow.1 hσ; have hτb := mem_glow.1 hτ
    have hcl := hd.fr.2.1
    rcases lt_trichotomy (gbin φ hmin Γ0 σ) (gbin φ hmin Γ0 τ) with h | h | h
    · have := (hcl τ hτb).1
      by_contra hc; push Not at hc
      exact this ⟨σ, h, by unfold gpr; rw [hd.sym]; exact hc⟩
    · have := (hcl σ hσb).2
      by_contra hc; push Not at hc
      exact this ⟨τ, Ne.symm hστ, h.symm, hc⟩
    · have := (hcl σ hσb).1
      by_contra hc; push Not at hc
      exact this ⟨τ, h, hc⟩
  have hF : Frame A φ S y Γ0 := ⟨hyS, fun σ _ τ _ => hd.sym _ _, fun σ _ => hdiag σ, hoff,
    fun σ _ => lt_of_lt_of_le hm (hd.hle σ)⟩
  -- positive semidefiniteness on `P`
  have hCI : C ⊆ I := by
    obtain ⟨-, σ, hσ, hCσ, -⟩ := hd.good.aff C rfl
    rw [hCσ]; exact filter_subset _ _
  have hpsd : PsdSpan A Γ0 P := by
    intro x hx
    have hQ := hd.good.psd x (fun i hi => hx i fun hP => hi (hCI (mem_filter.1 hP).1))
    have e : bil A (∑ i, x i • Γ0 i) (∑ i, x i • Γ0 i) = UGFinite.Q (gAS A φ hmin Γ0 y) x x := by
      rw [bil_sum_left]
      unfold UGFinite.Q
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bil_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ P
      · by_cases hj : j ∈ P
        · have hiS := (mem_filter.1 hi).2; have hjS := (mem_filter.1 hj).2
          simp only [gAS, if_pos (And.intro hiS hjS), gpr]; ring
        · rw [hx j hj]; ring
      · rw [hx i hi]; ring
    rw [e]; exact hQ
  have hθ1 : hmin ≤ ev φ ((2 : ℤ) ^ b • w) / D := by
    rw [hθw, hθdef]; nlinarith [one_le_pow₀ (n := b) (by norm_num : (1 : ℝ) ≤ 2)]
  have h0 : 0 < ev φ (Γ0 y) := lt_of_lt_of_le hm (hd.hle y)
  obtain ⟨htr, hend⟩ := affJump_spec O hD _ hPS hF hpsd hm (fun σ _ => hd.hle σ) hθ1 h0 hX
  rw [hθw] at htr hend
  have hchain := affCont_chain hd hθdef htr (fun _ _ => rfl) rfl hpos
  -- the boundary firing
  have hagE : AgreeOff Γe Γ0 y := htr.agree
  set e := endCfg A φ hmin Γ0 y I rst C Γe with he
  have hpθ : (0 : ℝ) < θ := by rw [hθdef]; positivity
  by_cases hfix : e.aff = some C ∧ NoBlk A φ S y Γe
  · -- the block is open: the bin is unchanged and `h(y) = θ`
    have hb : gbin φ hmin Γe y = gbin φ hmin Γ0 y := by
      by_contra hb; have : e.aff = none := by simp only [he, endCfg, contCfg, if_neg hb]
      rw [hfix.1] at this; simp at this
    have hlowE := glow_agree hagE hb
    have hpe : ∃ τ ∈ C, 0 < gpS A φ hmin Γe y τ := by
      by_contra hc; have : e.aff = none := by simp only [he, endCfg, contCfg, if_pos hb, if_neg hc]
      rw [hfix.1] at this; simp at this
    obtain ⟨τ, hτC, hτp⟩ := hpe
    have hτS : τ ∈ glow φ hmin Γe y := mem_glow_of_gpS_pos hτp
    rw [gpS_of_mem hτS] at hτp
    have hτP : τ ∈ P := mem_filter.2 ⟨hτC, by rw [← hlowE]; exact hτS⟩
    have hee : e = ⟨Γe, some y, I, ∅, rst, some C⟩ := by
      rw [he]; unfold endCfg contCfg; rw [if_pos hb]
      rw [if_pos ⟨τ, hτC, by rw [gpS_of_mem hτS]; exact hτp⟩]
    obtain ⟨σ, hσ⟩ : ∃ σ, selC A P y Γe = some σ := by
      cases hs : selC A P y Γe with
      | some σ => exact ⟨σ, rfl⟩
      | none => exact absurd (selC_none' hs τ hτP) (not_le.2 hτp)
    obtain ⟨hσP, hσp⟩ := selC_spec' hσ
    obtain ⟨hσC, hσS0⟩ := mem_filter.1 hσP
    have hσS : σ ∈ glow φ hmin Γe y := by rw [hlowE]; exact hσS0
    have hle : ev φ (Γe y) ≤ θ := by
      rcases hend with h | h | h
      · exact absurd hfix.2 h
      · exact h
      · exact absurd (h τ hτP) (not_le.2 hτp)
    have hfe : fixCfg A φ hmin Γ0 y I rst C P Γe = contCfg A φ hmin e y C (gfireV A Γe y σ) := by
      unfold fixCfg; rw [if_pos hfix, hσ]
    rw [hfe]
    have hgood : Good (gAS A φ hmin e.st y) (gview A φ hmin e y) := by
      rw [hee]; show Good (gAS A φ hmin Γe y) _
      rw [gAS_agree hagE hb]
      exact good_congr hd.good rfl rfl rfl rfl rfl
    have hfr : GFoldRoot A φ hmin e.st y := by
      rw [hee]; exact gfoldRoot_agree hagE hb hd.fr ⟨σ, hσS0, hσp⟩
    have hnbE : ∀ τ', ¬ GBlocked A φ hmin e.st y τ' := by
      rw [hee]
      rintro τ' ⟨hτb, hτp', hτle⟩
      have hτS' : τ' ∈ S := by show τ' ∈ glow φ hmin Γ0 y; rw [← hlowE]; exact mem_glow.2 hτb
      exact absurd hτle (not_le.2 (hfix.2 τ' hτS' hτp'))
    have hstep := affCont_step hd.sym (by rw [hee]) (by rw [hee]) hgood hfr hnbE hσC
      (by rw [hee]; exact hσS) (by rw [hee]; exact hσp)
    rw [show e.st = Γe by rw [hee]] at hstep
    refine ⟨hchain.trans (.single (GStep.fold hstep)), noCont_of_aff_none ?_⟩
    -- the boundary firing drops the bin
    have hσy : σ ≠ y := ne_of_mem_glow hσS
    have hσh : hmin ≤ ev φ (Γe σ) := by rw [hagE σ hσy]; exact hd.hle σ
    have hev1 : ev φ (gfireV A Γe y σ y) = ev φ (Γe y) - posR A Γe y σ * ev φ (Γe σ) := ev_fireAt A Γe σ
    have hpl := hfix.2 σ hσS0 hσp
    have hpR : (0 : ℝ) < posR A Γe y σ := by exact_mod_cast hσp
    have h10 : 0 < ev φ (gfireV A Γe y σ y) := by rw [hev1]; linarith
    have hlt : ev φ (gfireV A Γe y σ y) < θ := by rw [hev1]; nlinarith
    have hbne : gbin φ hmin (gfireV A Γe y σ) y ≠ gbin φ hmin e.st y := by
      rw [show e.st = Γe by rw [hee], hb]
      intro hb'
      have h1 : ((gbin φ hmin Γ0 y).toNat : ℤ) ≤ gbin φ hmin (gfireV A Γe y σ) y := by
        rw [hb', Int.toNat_of_nonneg (gbin_nonneg hm (hd.hle y))]
      have := (le_gbin_iff hm h10 _).1 h1
      rw [← hθdef] at this; linarith
    unfold contCfg; rw [if_neg hbne]
  · have hfe : fixCfg A φ hmin Γ0 y I rst C P Γe = e := by
      unfold fixCfg; rw [if_neg hfix]
    rw [hfe]
    refine ⟨hchain, ?_⟩
    by_cases hae : e.aff = none
    · exact noCont_of_aff_none hae
    · have hb : gbin φ hmin Γe y = gbin φ hmin Γ0 y := by
        by_contra hb; exact hae (by simp only [he, endCfg, contCfg, if_neg hb])
      have hea : e.aff = some C := by
        simp only [he, endCfg, contCfg, if_pos hb] at hae ⊢
        split_ifs at hae ⊢ with h
        · rfl
        · exact absurd rfl hae
      have hnbE : ¬ NoBlk A φ S y Γe := fun h => hfix ⟨hea, h⟩
      unfold NoBlk at hnbE; push Not at hnbE
      obtain ⟨τ, hτS, hτp, hτle⟩ := hnbE
      have hcur : e.cur = some y := by simp only [he, endCfg, contCfg, if_pos hb]
      have hest : e.st = Γe := by simp [he, endCfg]
      refine noCont_of_blocked hcur (τ := τ) ?_
      rw [hest]
      refine ⟨?_, hτp, hτle⟩
      rw [← mem_glow, glow_agree hagE hb]; exact hτS

end QuiverMutation.E2E.A
