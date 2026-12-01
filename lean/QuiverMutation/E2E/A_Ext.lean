import QuiverMutation.Affine.SpecF
import QuiverMutation.Affine.CostPoly

/-!
# E2E (A), task 1: the affine macro with a height floor (phantom node)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2. In the batched strategy (`E2E.GStep`, `LinN.BStep`) an affine block
(`affStart` followed by `affCont` steps) fires positive nodes of a non-positive-definite component `C` until
(i) `C` has no positive node, (ii) a T-position (a blocked pair), or (iii) **the bin of `y` drops** (the fold step
then clears the control). Such a block can have exponentially many firings (positive level), so a computable
implementation must jump. ACCEL-R's fueled macro `Affine.affMacroF` jumps to the end of a legal play stopped by
(i) or (ii) only.

**Phantom node.** Work in dimension `n + 2`: vectors `(u, a, b)` (`vx`), the form `A ⊕ [[2,0],[0,0]]` (`extA`),
the functional `(φ, θ/2, -θ/2)` (`extφ`). Lift the state by `y ↦ (Γ y, 1, 1)`, `k ↦ (Γ k, 0, 0)`, and add the
phantom root `ζ = (0, 1, 0)` to `S` (position `zp`; position `dp` is a dummy). Then all pairings and heights of
the original positions are unchanged, `⟨y, ζ⟩ = 2` stays constant along plays inside `P ⊆ S`, and `h(ζ) = θ/2`;
so the T-test at `ζ` is exactly `h(y) ≤ θ`. For `θ = ev φ w / D` the extended oracle costs one query of the
original oracle (`extO`, `extOracle`).

Main results:
* `TReach`: legal plays inside `P` with the floor `θ < h(y)` before every firing;
* **`affJump_spec`**: `affJump` returns the end of a `TReach` play that stops at a blocked pair, at `h(y) ≤ θ`, or
  when `P` is exhausted (`EndT`);
* `cost_affJump_le`: the cost bound of `Affine.cost_affMacroF_le_poly` in dimension `n + 2`.
-/

namespace QuiverMutation.E2E.A

open Matrix Accel Affine Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Extended vectors and positions -/

/-- The vector `(u, a, b)`. -/
def vx (u : Vec n) (a b : ℤ) : Vec (n + 2) :=
  Fin.snoc (α := fun _ => ℤ) (Fin.snoc (α := fun _ => ℤ) u a) b

/-- The embedded positions and coordinates. -/
def cc (i : Fin n) : Fin (n + 2) := i.castSucc.castSucc

/-- The phantom position (and coordinate). -/
def zp : Fin (n + 2) := (Fin.last n).castSucc

/-- The dummy position (and the compensating coordinate). -/
def dp : Fin (n + 2) := Fin.last (n + 1)

@[simp] lemma vx_cc (u : Vec n) (a b : ℤ) (i : Fin n) : vx u a b (cc i) = u i := by simp [vx, cc]
@[simp] lemma vx_zp (u : Vec n) (a b : ℤ) : vx u a b zp = a := by simp [vx, zp]
@[simp] lemma vx_dp (u : Vec n) (a b : ℤ) : vx u a b dp = b := by simp [vx, dp]

lemma cc_injective : Function.Injective (cc (n := n)) := fun a b h => by simpa [cc] using h
@[simp] lemma cc_inj {i j : Fin n} : cc i = cc j ↔ i = j := cc_injective.eq_iff
@[simp] lemma cc_ne_zp (i : Fin n) : cc i ≠ zp := by simp [cc, zp]
@[simp] lemma cc_ne_dp (i : Fin n) : cc i ≠ dp := by simp [cc, dp]
@[simp] lemma zp_ne_cc (i : Fin n) : zp ≠ cc i := (cc_ne_zp i).symm
@[simp] lemma dp_ne_cc (i : Fin n) : dp ≠ cc i := (cc_ne_dp i).symm
@[simp] lemma zp_ne_dp : (zp : Fin (n + 2)) ≠ dp := by simp [zp, dp]

lemma fin2_cases (P : Fin (n + 2) → Prop) (h1 : ∀ i, P (cc i)) (h2 : P zp) (h3 : P dp) : ∀ i, P i := by
  intro i
  induction i using Fin.lastCases with
  | last => exact h3
  | cast j =>
    induction j using Fin.lastCases with
    | last => exact h2
    | cast k => exact h1 k

lemma fin2_ext {α : Type*} {f g : Fin (n + 2) → α} (h1 : ∀ i, f (cc i) = g (cc i)) (h2 : f zp = g zp)
    (h3 : f dp = g dp) : f = g :=
  funext (fin2_cases _ h1 h2 h3)

lemma sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ i, f i = ∑ i, f (cc i) + f zp + f dp := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

/-- The first `n` coordinates. -/
def pr2 (v : Vec (n + 2)) : Vec n := fun i => v (cc i)

@[simp] lemma pr2_vx (u : Vec n) (a b : ℤ) : pr2 (vx u a b) = u := by funext i; simp [pr2]

lemma vx_eta (v : Vec (n + 2)) : v = vx (pr2 v) (v zp) (v dp) :=
  fin2_ext (fun i => by simp [pr2]) (by simp) (by simp)

lemma vx_sub (u v : Vec n) (a b c d : ℤ) : vx u a b - vx v c d = vx (u - v) (a - c) (b - d) :=
  fin2_ext (fun i => by simp) (by simp) (by simp)

lemma vx_smul (k : ℤ) (u : Vec n) (a b : ℤ) : k • vx u a b = vx (k • u) (k * a) (k * b) :=
  fin2_ext (fun i => by simp) (by simp) (by simp)

lemma vx_add (u v : Vec n) (a b c d : ℤ) : vx u a b + vx v c d = vx (u + v) (a + c) (b + d) :=
  fin2_ext (fun i => by simp) (by simp) (by simp)

lemma vx_zero : (vx (0 : Vec n) 0 0) = 0 := fin2_ext (fun i => by simp) (by simp) (by simp)

lemma vx_sum {ι : Type*} (s : Finset ι) (f : ι → Vec n) :
    ∑ k ∈ s, vx (f k) 0 0 = vx (∑ k ∈ s, f k) 0 0 :=
  fin2_ext (fun i => by rw [Finset.sum_apply, vx_cc, Finset.sum_apply]; simp)
    (by rw [Finset.sum_apply]; simp) (by rw [Finset.sum_apply]; simp)

lemma dot_vx (u v : Vec n) (a b c d : ℤ) : vx u a b ⬝ᵥ vx v c d = u ⬝ᵥ v + a * c + b * d := by
  simp only [dotProduct, sum_fin2, vx_cc, vx_zp, vx_dp]

/-! ### The extended form, functional and oracle -/

/-- The form `A ⊕ [[2,0],[0,0]]`. -/
def extA (A : Mat n) : Mat (n + 2) :=
  Fin.snoc (α := fun _ => Vec (n + 2))
    (Fin.snoc (α := fun _ => Vec (n + 2)) (fun i => vx (A i) 0 0) (vx 0 2 0)) (vx 0 0 0)

@[simp] lemma extA_cc (A : Mat n) (i : Fin n) : extA A (cc i) = vx (A i) 0 0 := by simp [extA, cc]
@[simp] lemma extA_zp (A : Mat n) : extA A zp = vx 0 2 0 := by simp [extA, zp]
@[simp] lemma extA_dp (A : Mat n) : extA A dp = vx 0 0 0 := by simp [extA, dp]

lemma extA_mulVec (A : Mat n) (v : Vec n) (c d : ℤ) : extA A *ᵥ vx v c d = vx (A *ᵥ v) (2 * c) 0 := by
  refine fin2_ext (fun i => ?_) ?_ ?_
  · show extA A (cc i) ⬝ᵥ vx v c d = _
    rw [extA_cc, dot_vx]; simp [mulVec, dotProduct]
  · show extA A zp ⬝ᵥ vx v c d = _
    rw [extA_zp, dot_vx]; simp
  · show extA A dp ⬝ᵥ vx v c d = _
    rw [extA_dp, dot_vx]; simp

lemma bil_vx (A : Mat n) (u v : Vec n) (a b c d : ℤ) :
    bil (extA A) (vx u a b) (vx v c d) = bil A u v + 2 * a * c := by
  unfold bil; rw [extA_mulVec, dot_vx]; ring

lemma extA_abs_le (A : Mat n) {a : ℕ} (hA : ∀ i j, |A i j| ≤ (a : ℤ)) :
    ∀ i j, |extA A i j| ≤ ((max a 2 : ℕ) : ℤ) := by
  have ha : (a : ℤ) ≤ ((max a 2 : ℕ) : ℤ) := by exact_mod_cast le_max_left a 2
  have h2 : (2 : ℤ) ≤ ((max a 2 : ℕ) : ℤ) := by exact_mod_cast le_max_right a 2
  refine fin2_cases _ (fun i => fin2_cases _ (fun j => ?_) ?_ ?_) (fin2_cases _ (fun j => ?_) ?_ ?_)
    (fin2_cases _ (fun j => ?_) ?_ ?_)
  · simp only [extA_cc, vx_cc]; exact (hA i j).trans ha
  all_goals simp only [extA_cc, extA_zp, extA_dp, vx_cc, vx_zp, vx_dp, Pi.zero_apply, abs_zero]
  all_goals first | positivity | norm_num

/-- The functional `(φ, θ/2, -θ/2)`. -/
noncomputable def extφ (φ : Fin n → ℝ) (θ : ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) φ (θ / 2)) (-(θ / 2))

lemma ev_ext (φ : Fin n → ℝ) (θ : ℝ) (v : Vec (n + 2)) :
    ev (extφ φ θ) v = ev φ (pr2 v) + θ / 2 * v zp - θ / 2 * v dp := by
  unfold ev
  rw [sum_fin2]
  simp [extφ, cc, zp, dp, pr2]
  ring

lemma ev_vx (φ : Fin n → ℝ) (θ : ℝ) (u : Vec n) (a b : ℤ) :
    ev (extφ φ θ) (vx u a b) = ev φ u + θ / 2 * a - θ / 2 * b := by
  rw [ev_ext]; simp

/-- The query vector of the extended oracle: `2D • u + (a - b) • w` for `v = (u, a, b)`. -/
def tv (D : ℕ) (w : Vec n) (v : Vec (n + 2)) : Vec n := ((2 * D : ℕ) : ℤ) • pr2 v + (v zp - v dp) • w

lemma ev_tv {φ : Fin n → ℝ} {D : ℕ} (hD : 0 < D) (w : Vec n) (v : Vec (n + 2)) :
    ev φ (tv D w v) = (2 * D : ℝ) * ev (extφ φ (ev φ w / D)) v := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold tv
  rw [ev_add, ev_smul, ev_smul, ev_ext]
  push_cast
  field_simp
  ring

/-- **The extended oracle**: one query of `O` per query. -/
def extO (O : RawO n) (D : ℕ) (w : Vec n) : RawO (n + 2) :=
  ⟨fun v => O.lin (tv D w v), fun x y a b => O.quad (tv D w x) (tv D w y) (tv D w a) (tv D w b)⟩

lemma sign_pos_mul' {c x : ℝ} (hc : 0 < c) : SignType.sign (c * x) = SignType.sign x := by
  rw [sign_mul, sign_pos hc, one_mul]

/-- The extended oracle is exact for `extφ φ (ev φ w / D)`. -/
def extOracle {φ : Fin n → ℝ} (O : Oracle φ) (D : ℕ) (hD : 0 < D) (w : Vec n) :
    Oracle (extφ φ (ev φ w / D)) where
  toRawO := extO O.toRawO D w
  lin_spec v := by
    show (O.lin (tv D w v)).val = _
    have hc : (0 : ℝ) < 2 * D := by have : (0 : ℝ) < D := by exact_mod_cast hD
                                    linarith
    rw [O.lin_spec, ev_tv hD, sign_pos_mul' hc]
  quad_spec x y a b := by
    show (O.quad (tv D w x) (tv D w y) (tv D w a) (tv D w b)).val = _
    have hc : (0 : ℝ) < (2 * D) * (2 * D) := by
      have : (0 : ℝ) < D := by exact_mod_cast hD
      positivity
    set f := extφ φ (ev φ w / D)
    rw [O.quad_spec, ev_tv hD, ev_tv hD, ev_tv hD, ev_tv hD]
    rw [show (2 * D : ℝ) * ev f x * ((2 * D : ℝ) * ev f y) - 2 * ((2 * D : ℝ) * ev f a * ((2 * D : ℝ) * ev f b))
      = ((2 * D) * (2 * D)) * (ev f x * ev f y - 2 * (ev f a * ev f b)) by ring]
    exact sign_pos_mul' hc

lemma cost_extO_lin (O : RawO n) (D : ℕ) (w : Vec n) (v : Vec (n + 2)) :
    ((extO O D w).lin v).cost = (O.lin (tv D w v)).cost := rfl

/-! ### Lifted states -/

/-- The lifted state: `y ↦ (Γ y, 1, 1)`, `k ↦ (Γ k, 0, 0)`, the phantom root `(0, 1, 0)`, the dummy `0`. -/
def liftS (Γ : Fin n → Vec n) (y : Fin n) : Fin (n + 2) → Vec (n + 2) :=
  Fin.snoc (α := fun _ => Vec (n + 2))
    (Fin.snoc (α := fun _ => Vec (n + 2))
      (fun k => vx (Γ k) (if k = y then 1 else 0) (if k = y then 1 else 0)) (vx 0 1 0)) (vx 0 0 0)

@[simp] lemma liftS_cc (Γ : Fin n → Vec n) (y k : Fin n) :
    liftS Γ y (cc k) = vx (Γ k) (if k = y then 1 else 0) (if k = y then 1 else 0) := by simp [liftS, cc]
@[simp] lemma liftS_zp (Γ : Fin n → Vec n) (y : Fin n) : liftS Γ y zp = vx 0 1 0 := by simp [liftS, zp]
@[simp] lemma liftS_dp (Γ : Fin n → Vec n) (y : Fin n) : liftS Γ y dp = vx 0 0 0 := by simp [liftS, dp]

/-- The projection of an extended state. -/
def projS (Γ' : Fin (n + 2) → Vec (n + 2)) : Fin n → Vec n := fun k => pr2 (Γ' (cc k))

@[simp] lemma projS_liftS (Γ : Fin n → Vec n) (y : Fin n) : projS (liftS Γ y) = Γ := by
  funext k; simp [projS]

/-- The extended lower set: `S` and the phantom root. -/
def extS (S : Finset (Fin n)) : Finset (Fin (n + 2)) := insert zp (S.image cc)

/-- The extended play set. -/
def extP (P : Finset (Fin n)) : Finset (Fin (n + 2)) := P.image cc

@[simp] lemma cc_mem_extS {S : Finset (Fin n)} {k : Fin n} : cc k ∈ extS S ↔ k ∈ S := by
  simp [extS, cc_injective.eq_iff]
@[simp] lemma zp_mem_extS (S : Finset (Fin n)) : zp ∈ extS S := by simp [extS]
@[simp] lemma dp_not_mem_extS (S : Finset (Fin n)) : dp ∉ extS S := by
  intro h
  simp only [extS, mem_insert, mem_image] at h
  rcases h with h | ⟨x, _, h⟩
  · exact zp_ne_dp h.symm
  · exact cc_ne_dp x h
@[simp] lemma cc_mem_extP {P : Finset (Fin n)} {k : Fin n} : cc k ∈ extP P ↔ k ∈ P := by
  simp [extP, cc_injective.eq_iff]
@[simp] lemma zp_not_mem_extP (P : Finset (Fin n)) : zp ∉ extP P := by
  simp [extP]
@[simp] lemma dp_not_mem_extP (P : Finset (Fin n)) : dp ∉ extP P := by
  simp [extP]

lemma extP_subset {P S : Finset (Fin n)} (h : P ⊆ S) : extP P ⊆ extS S := by
  intro x hx
  simp only [extP, mem_image] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact cc_mem_extS.2 (h hk)

variable (A : Mat n) (φ : Fin n → ℝ) (θ : ℝ)

lemma posR_lift_cc (Γ : Fin n → Vec n) {y σ : Fin n} (hσ : σ ≠ y) :
    posR (extA A) (liftS Γ y) (cc y) (cc σ) = posR A Γ y σ := by
  unfold posR; rw [liftS_cc, liftS_cc, if_pos rfl, if_neg hσ, bil_vx]; ring

lemma posR_lift_zp (Γ : Fin n → Vec n) (y : Fin n) : posR (extA A) (liftS Γ y) (cc y) zp = 2 := by
  unfold posR; rw [liftS_cc, liftS_zp, if_pos rfl, bil_vx]; simp [bil]

lemma ev_lift_cc (Γ : Fin n → Vec n) (y k : Fin n) : ev (extφ φ θ) (liftS Γ y (cc k)) = ev φ (Γ k) := by
  rw [liftS_cc, ev_vx]; ring

lemma ev_lift_zp (Γ : Fin n → Vec n) (y : Fin n) : ev (extφ φ θ) (liftS Γ y zp) = θ / 2 := by
  rw [liftS_zp, ev_vx]; simp [ev]

lemma fireAt_lift (Γ : Fin n → Vec n) {y σ : Fin n} (hσ : σ ≠ y) :
    fireAt (extA A) (liftS Γ y) (cc y) (cc σ) = liftS (fireAt A Γ y σ) y := by
  unfold fireAt
  rw [posR_lift_cc A Γ hσ]
  refine fin2_ext (fun k => ?_) ?_ ?_
  · by_cases hk : k = y
    · subst hk
      rw [Function.update_self, liftS_cc, liftS_cc, liftS_cc, Function.update_self, if_pos rfl, if_neg hσ,
        vx_smul, vx_sub]
      simp
    · rw [Function.update_of_ne (by simpa using hk), liftS_cc, liftS_cc, Function.update_of_ne hk]
  · rw [Function.update_of_ne (by simp), liftS_zp, liftS_zp]
  · rw [Function.update_of_ne (by simp), liftS_dp, liftS_dp]

/-! ### Legal plays with a floor -/

variable {A φ θ}

/-- No blocked pair: every positive node `τ ∈ S` has `p_τ h(τ) < h(y)`. -/
def NoBlk (A : Mat n) (φ : Fin n → ℝ) (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  ∀ τ ∈ S, 0 < posR A Γ y τ → (posR A Γ y τ : ℝ) * ev φ (Γ τ) < ev φ (Γ y)

variable (A φ θ) in
/-- **Legal plays inside `P` with the floor `θ`**: positive firings of nodes of `P`, each from a state with no
blocked pair and `θ < h(y)`. -/
inductive TReach (S P : Finset (Fin n)) (y : Fin n) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | refl (Γ : Fin n → Vec n) : TReach S P y Γ Γ
  | step {Γ Γ' : Fin n → Vec n} (σ : Fin n) : NoBlk A φ S y Γ → θ < ev φ (Γ y) → σ ∈ P →
      0 < posR A Γ y σ → TReach S P y (fireAt A Γ y σ) Γ' → TReach S P y Γ Γ'

variable (A φ θ) in
/-- The end of a floored play: a blocked pair, `h(y) ≤ θ`, or no positive node of `P`. -/
def EndT (S P : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Prop :=
  ¬ NoBlk A φ S y Γ ∨ ev φ (Γ y) ≤ θ ∨ ∀ σ ∈ P, posR A Γ y σ ≤ 0

variable {S P : Finset (Fin n)} {y : Fin n}

lemma tpos_lift_iff (hyS : y ∉ S) (Γ : Fin n → Vec n) :
    TPosR (extA A) (extφ φ θ) (extS S) (cc y) (liftS Γ y) ↔
      ¬ NoBlk A φ S y Γ ∨ ev φ (Γ y) ≤ θ := by
  have hne : ∀ σ ∈ S, σ ≠ y := fun σ hσ h => hyS (h ▸ hσ)
  unfold TPosR NoBlk
  constructor
  · rintro (hall | ⟨σ', hσ', hp, hle⟩)
    · exfalso
      have := hall zp (zp_mem_extS S)
      rw [posR_lift_zp] at this; omega
    · simp only [extS, mem_insert, mem_image] at hσ'
      rcases hσ' with rfl | ⟨σ, hσ, rfl⟩
      · right
        rw [posR_lift_zp, ev_lift_cc, ev_lift_zp] at hle
        push_cast at hle; linarith
      · left
        rw [posR_lift_cc A Γ (hne σ hσ), ev_lift_cc, ev_lift_cc] at hle
        rw [posR_lift_cc A Γ (hne σ hσ)] at hp
        push Not
        exact ⟨σ, hσ, hp, hle⟩
  · rintro (h | h)
    · push Not at h
      obtain ⟨σ, hσ, hp, hle⟩ := h
      right
      refine ⟨cc σ, cc_mem_extS.2 hσ, by rw [posR_lift_cc A Γ (hne σ hσ)]; exact hp, ?_⟩
      rw [posR_lift_cc A Γ (hne σ hσ), ev_lift_cc, ev_lift_cc]; exact hle
    · right
      refine ⟨zp, zp_mem_extS S, by rw [posR_lift_zp]; norm_num, ?_⟩
      rw [posR_lift_zp, ev_lift_cc, ev_lift_zp]; push_cast; linarith

lemma frame_lift (hθ : 0 < θ) {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) :
    Frame (extA A) (extφ φ θ) (extS S) (cc y) (liftS Γ y) := by
  have hne : ∀ σ ∈ S, σ ≠ y := fun σ hσ h => hF.yS (h ▸ hσ)
  have mem : ∀ x ∈ extS S, x = zp ∨ ∃ σ ∈ S, x = cc σ := by
    intro x hx
    simp only [extS, mem_insert, mem_image] at hx
    rcases hx with h | ⟨σ, hσ, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨σ, hσ, h.symm⟩
  have bcc : ∀ σ ∈ S, ∀ τ ∈ S, bil (extA A) (liftS Γ y (cc σ)) (liftS Γ y (cc τ)) = bil A (Γ σ) (Γ τ) := by
    intro σ hσ τ hτ
    rw [liftS_cc, liftS_cc, if_neg (hne σ hσ), if_neg (hne τ hτ), bil_vx]; ring
  have bz1 : ∀ σ ∈ S, bil (extA A) (liftS Γ y (cc σ)) (liftS Γ y zp) = 0 := by
    intro σ hσ; rw [liftS_cc, liftS_zp, if_neg (hne σ hσ), bil_vx]; simp [bil]
  have bz2 : ∀ σ ∈ S, bil (extA A) (liftS Γ y zp) (liftS Γ y (cc σ)) = 0 := by
    intro σ hσ; rw [liftS_cc, liftS_zp, if_neg (hne σ hσ), bil_vx]; simp [bil]
  have bzz : bil (extA A) (liftS Γ y zp) (liftS Γ y zp) = 2 := by
    rw [liftS_zp, bil_vx]; simp [bil]
  refine ⟨?_, fun a ha b hb => ?_, fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha => ?_⟩
  · intro h
    rcases mem _ h with h' | ⟨σ, hσ, h'⟩
    · exact cc_ne_zp y h'
    · exact hne σ hσ (cc_injective h').symm
  · rcases mem a ha with rfl | ⟨σ, hσ, rfl⟩ <;> rcases mem b hb with rfl | ⟨τ, hτ, rfl⟩
    · rfl
    · rw [bz1 τ hτ, bz2 τ hτ]
    · rw [bz1 σ hσ, bz2 σ hσ]
    · rw [bcc σ hσ τ hτ, bcc τ hτ σ hσ]; exact hF.symm σ hσ τ hτ
  · rcases mem a ha with rfl | ⟨σ, hσ, rfl⟩
    · exact bzz
    · rw [bcc σ hσ σ hσ]; exact hF.diag σ hσ
  · rcases mem a ha with rfl | ⟨σ, hσ, rfl⟩ <;> rcases mem b hb with rfl | ⟨τ, hτ, rfl⟩
    · exact absurd rfl hab
    · rw [bz2 τ hτ]
    · rw [bz1 σ hσ]
    · rw [bcc σ hσ τ hτ]; exact hF.off σ hσ τ hτ (fun h => hab (by rw [h]))
  · rcases mem a ha with rfl | ⟨σ, hσ, rfl⟩
    · rw [ev_lift_zp]; linarith
    · rw [ev_lift_cc]; exact hF.hpos σ hσ

lemma psdSpan_lift (hyP : y ∉ P) {Γ : Fin n → Vec n} (h : PsdSpan A Γ P) :
    PsdSpan (extA A) (liftS Γ y) (extP P) := by
  intro x hx
  have hz : x zp = 0 := hx zp (zp_not_mem_extP P)
  have hd : x dp = 0 := hx dp (dp_not_mem_extP P)
  have hy : x (cc y) = 0 := hx (cc y) (by rw [cc_mem_extP]; exact hyP)
  have hsum : ∑ i, x i • liftS Γ y i = vx (∑ k, x (cc k) • Γ k) 0 0 := by
    rw [sum_fin2, hz, hd, zero_smul, zero_smul, add_zero, add_zero]
    have : ∀ k, x (cc k) • liftS Γ y (cc k) = vx (x (cc k) • Γ k) 0 0 := by
      intro k
      by_cases hk : k = y
      · subst hk; rw [hy, zero_smul, zero_smul, vx_zero]
      · rw [liftS_cc, if_neg hk, vx_smul]; simp
    simp only [this]
    exact vx_sum _ _
  rw [hsum, bil_vx]
  have := h (fun k => x (cc k)) (fun k hk => hx (cc k) (by rw [cc_mem_extP]; exact hk))
  simpa using this

/-- **Plays of the extended macro are floored plays of the original state.** -/
theorem reach_back (hyS : y ∉ S) (hPS : P ⊆ S) {Γ : Fin n → Vec n} {Γ'' : Fin (n + 2) → Vec (n + 2)}
    (h : Affine.Reach (extA A) (extφ φ θ) (extS S) (cc y) (extP P) (liftS Γ y) Γ'') :
    Γ'' = liftS (projS Γ'') y ∧ TReach A φ θ S P y Γ (projS Γ'') := by
  generalize hL : liftS Γ y = L at h
  induction h generalizing Γ with
  | refl => subst hL; exact ⟨by rw [projS_liftS], by rw [projS_liftS]; exact .refl _⟩
  | @step Γ1 Γ2 σ' hT hσ' hp _ ih =>
    subst hL
    simp only [extP, mem_image] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := hσ'
    have hσy : σ ≠ y := fun e => hyS (e ▸ hPS hσ)
    rw [fireAt_lift A Γ hσy] at ih
    obtain ⟨h1, h2⟩ := ih rfl
    refine ⟨h1, ?_⟩
    rw [tpos_lift_iff hyS, not_or, not_not, not_le] at hT
    rw [posR_lift_cc A Γ hσy] at hp
    exact .step σ hT.1 hT.2 hσ hp h2

/-! ### The jump -/

variable (A) in
/-- **The affine jump with floor `θ = ev φ w / D`**: the fueled affine macro on the lifted state. -/
def affJump (O : RawO n) (D : ℕ) (w : Vec n) (S : Finset (Fin n)) (y : Fin n) (X : ℕ) (Γ : Fin n → Vec n)
    (P : Finset (Fin n)) : Costed (Fin n → Vec n) := do
  let r ← affMacroF (extA A) (extO O D w) (extS S) (cc y) (X + 1) (liftS Γ y) (extP P)
  pure (projS r)

/-- **The affine jump returns the end of a floored legal play.** Hypotheses: the frame of the reduction of
`y` modulo `S` (`S` obtuse, roots of positive height), `P ⊆ S` positive semidefinite, `h_min ≤ h` on `S`,
`h_min ≤ θ = ev φ w / D`, `0 < h(y) ≤ h_min · 2^X`. -/
theorem affJump_spec (O : Oracle φ) {D : ℕ} (hD : 0 < D) (w : Vec n) (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : Frame A φ S y Γ) (hpsd : PsdSpan A Γ P) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (hθ : hmin ≤ ev φ w / D) (h0 : 0 < ev φ (Γ y)) {X : ℕ}
    (hH : ev φ (Γ y) ≤ hmin * 2 ^ X) :
    TReach A φ (ev φ w / D) S P y Γ (affJump A O D w S y X Γ P).val ∧
      EndT A φ (ev φ w / D) S P y (affJump A O D w S y X Γ P).val := by
  set θ := ev φ w / D with hθdef
  have hyS : y ∉ S := hF.yS
  have hyP : y ∉ P := fun h => hyS (hPS h)
  have hθ0 : 0 < θ := lt_of_lt_of_le hm hθ
  have hF' := frame_lift hθ0 hF
  have hpsd' := psdSpan_lift (A := A) hyP hpsd
  have hmle' : ∀ σ ∈ extS S, hmin / 2 ≤ ev (extφ φ θ) (liftS Γ y σ) := by
    intro σ hσ
    simp only [extS, mem_insert, mem_image] at hσ
    rcases hσ with rfl | ⟨τ, hτ, rfl⟩
    · rw [ev_lift_zp]; linarith
    · rw [ev_lift_cc]; linarith [hmle τ hτ]
  have h0' : 0 < ev (extφ φ θ) (liftS Γ y (cc y)) := by rw [ev_lift_cc]; exact h0
  have hH' : ev (extφ φ θ) (liftS Γ y (cc y)) ≤ hmin / 2 * 2 ^ (X + 1) := by
    rw [ev_lift_cc, pow_succ]; linarith
  obtain ⟨hreach, hend⟩ := affMacroF_spec (extA A) (extOracle O D hD w) (extP_subset hPS) hF' hpsd'
    (by linarith) hmle' h0' hH'
  have e : (extOracle O D hD w).toRawO = extO O.toRawO D w := rfl
  rw [e] at hreach
  have hval : (affJump A O D w S y X Γ P).val =
      projS (affMacroF (extA A) (extO O D w) (extS S) (cc y) (X + 1) (liftS Γ y) (extP P)).val := rfl
  obtain ⟨heq, htr⟩ := reach_back hyS hPS hreach
  refine ⟨by rw [hval]; exact htr, ?_⟩
  rw [hval]
  set Γe := projS (affMacroF (extA A) (extO O D w) (extS S) (cc y) (X + 1) (liftS Γ y) (extP P)).val
  change EndP (extA A) (extφ φ θ) (extS S) (extP P) (cc y)
    (affMacroF (extA A) (extO O D w) (extS S) (cc y) (X + 1) (liftS Γ y) (extP P)).val at hend
  rw [heq] at hend
  rcases hend with hT | hP
  · rcases (tpos_lift_iff hyS Γe).1 hT with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr fun σ hσ => ?_)
    have hσy : σ ≠ y := fun e => hyP (e ▸ hσ)
    have := hP (cc σ) (cc_mem_extP.2 hσ)
    rwa [posR_lift_cc A Γe hσy] at this

/-! ### Cost -/

lemma smallV_lift {E : ℕ} {Γ : Fin n → Vec n} (hΓ : ∀ i, SmallV E (Γ i)) (y : Fin n) :
    ∀ i, SmallV (max E 1) (liftS Γ y i) := by
  have h1 : (1 : ℤ) ≤ ((max E 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right E 1
  have hE : ∀ k j, |Γ k j| ≤ ((max E 1 : ℕ) : ℤ) := fun k j =>
    (hΓ k j).trans (by exact_mod_cast le_max_left E 1)
  refine fin2_cases _ (fun k => fin2_cases _ (fun j => ?_) ?_ ?_) (fin2_cases _ (fun j => ?_) ?_ ?_)
    (fin2_cases _ (fun j => ?_) ?_ ?_)
  · simp only [liftS_cc, vx_cc]; exact hE k j
  all_goals simp only [liftS_cc, liftS_zp, liftS_dp, vx_cc, vx_zp, vx_dp, Pi.zero_apply, abs_zero]
  all_goals (try split_ifs) <;> first | positivity | (simp only [abs_one]; exact h1)

lemma smallV_tv {D V : ℕ} {w : Vec n} {W : ℕ} (hw : SmallV W w) {v : Vec (n + 2)} (hv : SmallV V v) :
    SmallV (2 * D * V + 2 * V * W) (tv D w v) := by
  intro i
  unfold tv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pr2]
  have h1 := hv (cc i); have h2 := hv zp; have h3 := hv dp; have h4 := hw i
  have hab : |v zp - v dp| ≤ 2 * (V : ℤ) := by
    calc |v zp - v dp| ≤ |v zp| + |v dp| := abs_sub _ _
      _ ≤ 2 * V := by linarith
  calc |((2 * D : ℕ) : ℤ) * v (cc i) + (v zp - v dp) * w i|
      ≤ |((2 * D : ℕ) : ℤ) * v (cc i)| + |(v zp - v dp) * w i| := abs_add_le _ _
    _ ≤ (2 * D : ℕ) * V + 2 * V * W := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * D : ℕ) : ℤ))]
        gcongr
    _ = ((2 * D * V + 2 * V * W : ℕ) : ℤ) := by push_cast; ring

/-- **Cost of the affine jump**: the polynomial bound of the fueled macro in dimension `n + 2`, with oracle
queries on vectors with entries `≤ 2V(D + W)`. -/
theorem cost_affJump_le (O : RawO n) {Co V a D W E X : ℕ} {w : Vec n} (hw : SmallV W w)
    (hO : ∀ v : Vec n, SmallV (2 * D * V + 2 * V * W) v → (O.lin v).cost ≤ Co)
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hV : Vq (n + 2) (max a 2) (max E 1) (X + 1) ≤ V)
    {Γ : Fin n → Vec n} (hΓ : ∀ i, SmallV E (Γ i)) (S P : Finset (Fin n)) (y : Fin n) :
    (affJump A O D w S y X Γ P).cost ≤ CFP (n + 2) (max a 2) (Nat.size (max E 1)) (X + 1) Co := by
  have hO' : ∀ v : Vec (n + 2), SmallV V v → ((extO O D w).lin v).cost ≤ Co := fun v hv => by
    rw [cost_extO_lin]; exact hO _ (smallV_tv hw hv)
  have h := cost_affMacroF_le_poly (extA A) (extO O D w) (extS S) (cc y) hO' (extA_abs_le A hA) hV
    (smallV_lift hΓ y) (extP P)
  simpa [affJump] using h

end QuiverMutation.E2E.A
