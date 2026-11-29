import QuiverMutation.AccelPoly
import QuiverMutation.KBound

/-!
# The caps of ACCEL-R in normalization-free form (writeup Lemma `caps`(a), item 1 of the road to P)

`accel_at_good'` needs `max_a |ψ(e_a)| ≤ η·h_*·B`. With `ψ = η (φ_u ∘ L)` and `φ_u = ℓ⁺ − u ℓ⁻`, this reduces
to normalization-free quantities of the transported basis vectors `x_a = L e_a`:
* the adjugate ratio `K_a = |ℓ⁺(x_a) ℓ⁻(x_a)| / |ℓ⁺·y⁺|` (bounded by `Kc n β` in the order frame, `KBound`);
* the wall ratio `r_a = u |ℓ⁻(x_a)| / |ℓ⁺(x_a)|`.

`ratio_le`: `|a − u b| ≤ √u √E √K (r^{-1/2} + r^{1/2})`. `accel_caps`: ACCEL-R at a good value with `B`
determined by bounds on `K_a` and `r_a`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ} {B : Mat n}

namespace Accel

/-- `|a − u b| ≤ √u √E √(|ab|/E) (1/√r + √r)` with `r = u|b|/|a|`: the right side is `|a| + u|b|`. -/
lemma ratio_le {a b u E : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hu : 0 < u) (hE : 0 < E) :
    |a - u * b| ≤ Real.sqrt u * Real.sqrt E * Real.sqrt (|a * b| / E) *
      (1 / Real.sqrt (u * |b| / |a|) + Real.sqrt (u * |b| / |a|)) := by
  have hA : 0 < |a| := abs_pos.2 ha
  have hB : 0 < |b| := abs_pos.2 hb
  have hr : 0 < u * |b| / |a| := by positivity
  have hsr := Real.sqrt_pos.2 hr
  -- √u √E √(|ab|/E) = √(u |a| |b|)
  have e1 : Real.sqrt u * Real.sqrt E * Real.sqrt (|a * b| / E) = Real.sqrt (u * |a| * |b|) := by
    rw [← Real.sqrt_mul hu.le, ← Real.sqrt_mul (by positivity), abs_mul]
    congr 1; field_simp
  -- √(u|a||b|) / √r = |a| and √(u|a||b|) √r = u|b|
  have e2 : Real.sqrt (u * |a| * |b|) * (1 / Real.sqrt (u * |b| / |a|)) = |a| := by
    rw [mul_one_div, ← Real.sqrt_div' _ hr.le]
    rw [show u * |a| * |b| / (u * |b| / |a|) = |a| ^ 2 by field_simp]
    exact Real.sqrt_sq hA.le
  have e3 : Real.sqrt (u * |a| * |b|) * Real.sqrt (u * |b| / |a|) = u * |b| := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show u * |a| * |b| * (u * |b| / |a|) = (u * |b|) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [e1, mul_add, e2, e3]
  calc |a - u * b| ≤ |a| + |u * b| := abs_sub _ _
    _ = |a| + u * |b| := by rw [abs_mul, abs_of_pos hu]

/-- **The height cap from the normalization-free quantities**: with `H = η √u min(δ,2) √(ν_low |ℓ⁺y⁺|) B`,
`0 < H` and `|ψ(e_a)| ≤ H` (the hypotheses `hHpos`, `hH`, `hBn` of `accel_at_good'`, the last one with
equality). -/
theorem caps_height (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    (hne : ∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0 ∧ ev (ellM sd) (L *ᵥ simple a) ≠ 0)
    {Kmax rlo rhi : ℝ} (hrlo : 0 < rlo)
    (hK : ∀ a, |ev (ellP sd) (L *ᵥ simple a) * ev (ellM sd) (L *ᵥ simple a)| / |ellP sd ⬝ᵥ sd.yp| ≤ Kmax)
    (hr : ∀ a, rlo ≤ u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ∧
      u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ≤ rhi)
    {Bn : ℕ}
    (hBn : Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) ≤
      min δ 2 * Real.sqrt (nuLow n (wT n β)) * Bn) :
    0 < η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn ∧
      ∀ a, |ev ψ (simple a)| ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn := by
  set E := |ellP sd ⬝ᵥ sd.yp| with hEdef
  have hE : 0 < E := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsE : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  have hnu : 0 < nuLow n (wT n β) := nuLow_pos n _ (Nat.pos_of_ne_zero fun h => by subst h; exact i0.elim0)
  -- the per-vector bound
  have hφ : ∀ a, |ev (phiU sd u) (L *ᵥ simple a)| ≤
      Real.sqrt u * Real.sqrt E * (min δ 2 * Real.sqrt (nuLow n (wT n β)) * Bn) := by
    intro a
    obtain ⟨hp, hm⟩ := hne a
    set x := L *ᵥ simple a
    have hev : ev (phiU sd u) x = ev (ellP sd) x - u * ev (ellM sd) x := by
      simp only [phiU, pF, qF, ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [hev]
    refine (ratio_le hp hm hu hE).trans ?_
    obtain ⟨hr1, hr2⟩ := hr a
    set r := u * |ev (ellM sd) x| / |ev (ellP sd) x|
    have hr0 : 0 < r := lt_of_lt_of_le hrlo hr1
    have hKa : Real.sqrt (|ev (ellP sd) x * ev (ellM sd) x| / E) ≤ Real.sqrt Kmax :=
      Real.sqrt_le_sqrt (hK a)
    have hsum : 1 / Real.sqrt r + Real.sqrt r ≤ 1 / Real.sqrt rlo + Real.sqrt rhi := by
      have h1 : 1 / Real.sqrt r ≤ 1 / Real.sqrt rlo :=
        one_div_le_one_div_of_le (Real.sqrt_pos.2 hrlo) (Real.sqrt_le_sqrt hr1)
      have h2 : Real.sqrt r ≤ Real.sqrt rhi := Real.sqrt_le_sqrt hr2
      linarith
    have hpos1 : 0 ≤ 1 / Real.sqrt r + Real.sqrt r := by positivity
    calc Real.sqrt u * Real.sqrt E * Real.sqrt (|ev (ellP sd) x * ev (ellM sd) x| / E) *
          (1 / Real.sqrt r + Real.sqrt r)
        ≤ Real.sqrt u * Real.sqrt E * Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) := by
          gcongr
      _ = Real.sqrt u * Real.sqrt E * (Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi)) := by ring
      _ ≤ _ := by gcongr
  -- `B ≥ 1`, since the left side of `hBn` is positive
  have hBpos : (0 : ℝ) < Bn := by
    obtain ⟨hp, hm⟩ := hne i0
    have hK0 : 0 < Kmax := lt_of_lt_of_le (by positivity) (hK i0)
    have hl : 0 < Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) := by
      have := Real.sqrt_pos.2 hK0
      have := Real.sqrt_pos.2 hrlo
      have : 0 ≤ Real.sqrt rhi := Real.sqrt_nonneg _
      positivity
    by_contra hc; push Not at hc
    have : min δ 2 * Real.sqrt (nuLow n (wT n β)) * Bn ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  -- the initial heights and the cap
  set H := η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * E))) * Bn with hHdef
  have hsplit : Real.sqrt (nuLow n (wT n β) * E) = Real.sqrt (nuLow n (wT n β)) * Real.sqrt E :=
    Real.sqrt_mul hnu.le E
  have hHpos : 0 < H := by
    have := Real.sqrt_pos.2 (mul_pos hnu hE)
    have : 0 < min δ 2 := lt_min hδ two_pos
    positivity
  have hH : ∀ a, |ev ψ (simple a)| ≤ H := fun a => by
    rw [hψ, abs_mul, abs_of_pos hη, hHdef, hsplit]
    have := hφ a
    have e : η * (Real.sqrt u * (min δ 2 * (Real.sqrt (nuLow n (wT n β)) * Real.sqrt E))) * Bn =
        η * (Real.sqrt u * Real.sqrt E * (min δ 2 * Real.sqrt (nuLow n (wT n β)) * Bn)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this hη.le
  exact ⟨hHpos, hH⟩

/-- **ACCEL-R at a good value, with the caps in normalization-free form.** If every transported basis vector
`x_a = L e_a` has adjugate ratio `K_a ≤ Kmax` and wall ratio `r_a ∈ [rlo, rhi]`, then ACCEL-R reaches the
simple system within `n·log₂ B + n·ubd(n, B)·(n·log₂ B + 1)` macro-steps for every natural `B` with
`√Kmax·(1/√rlo + √rhi) ≤ min(δ, 2)·√(νlow)·B`. -/
theorem accel_caps (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    (hne : ∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0 ∧ ev (ellM sd) (L *ᵥ simple a) ≠ 0)
    {Kmax rlo rhi : ℝ} (hrlo : 0 < rlo)
    (hK : ∀ a, |ev (ellP sd) (L *ᵥ simple a) * ev (ellM sd) (L *ᵥ simple a)| / |ellP sd ⬝ᵥ sd.yp| ≤ Kmax)
    (hr : ∀ a, rlo ≤ u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ∧
      u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ≤ rhi)
    {Bn : ℕ}
    (hBn : Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) ≤
      min δ 2 * Real.sqrt (nuLow n (wT n β)) * Bn) :
    ∃ (w0 : Mat n) (Γ' : St B (phiU sd u)) (c t d : ℕ) (s : Bool),
      Call (sysUG B (phiU sd u)) (fun r => ubd r Bn) Finset.univ
        ⟨fun a => L *ᵥ normPos ψ (simple a), TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU
          hroots hgenL hη hu (fun x hx => by have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith)
          hψ⟩ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) := by
  obtain ⟨hHpos, hH⟩ := caps_height hskew hup hconn hwild sd i0 hβ hgram hU hroots hgenL hη hu hδ hgood hψ hne
    hrlo hK hr hBn
  exact accel_at_good' hskew hup hconn hwild sd i0 hβ hgram hU hroots hgenL hη hu hδ hgood hψ hHpos hH
    le_rfl

/-! ### The adjugate ratio in the order frame -/

/-- `(φ ᵥ* L)_a = φ(L e_a)`. -/
lemma vecMul_toReal_apply (φ : Fin n → ℝ) (L : Mat n) (a : Fin n) :
    (φ ᵥ* toReal L) a = ev φ (L *ᵥ simple a) := by
  simp [vecMul, dotProduct, ev, toReal, mulVec, simple, Pi.single_apply]

/-- **Transport of the adjugate ratio.** At a transport map `L` (`Lᵀ U₀ L = U`), the ratio
`|ℓ⁺(L e_a) ℓ⁻(L e_a)| / |ℓ⁺·y⁺|` of the acyclic quiver equals the ratio `K_aa` of the order frame `U`, so it
is at most `Kc n β'` when the entries of `U` are bounded by `β'` (`KBound.K_le`). -/
theorem K_transport (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) {β' : ℕ} (hβ' : ∀ i j, |quiverOfGram U i j| ≤ β') (a : Fin n) :
    |ev (ellP sd) (L *ᵥ simple a) * ev (ellM sd) (L *ᵥ simple a)| / |ellP sd ⬝ᵥ sd.yp| ≤ Kc n β' := by
  have hU0 := companion_isUnitri B
  have hcU : companion (quiverOfGram U) = U := companion_quiverOfGram hU
  have hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram hU0 hU hgram
    show reflProd (cartan B) simple * L = _
    rwa [cartan_eq_companion_add hskew hup]
  have hdetL := det_isUnit_of_gram hU0 hU hgram
  set Li := L⁻¹ with hLi
  have hLLi : L * Li = 1 := mul_nonsing_inv L hdetL
  have hLiL : Li * L = 1 := nonsing_inv_mul L hdetL
  set c := reflProd (U + Uᵀ) simple with hcdef
  have hc : c = Li * coxeter B * L := by
    rw [Matrix.mul_assoc, hcox, ← Matrix.mul_assoc, hLiL, Matrix.one_mul]
  have hR1 : toReal L * toReal Li = 1 := by rw [← toReal_mul, hLLi]; ext i j; simp [toReal, Matrix.one_apply]
  set y := toReal Li *ᵥ sd.yp with hy
  set ℓ := ellP sd ᵥ* toReal L with hℓ
  have hLy : toReal L *ᵥ y = sd.yp := by rw [hy, mulVec_mulVec, hR1, one_mulVec]
  -- the hypotheses of `K_le`
  have hsimple : (toReal c).charpoly.rootMultiplicity sd.ρ = 1 := by
    have h1 : (coxeter B).charpoly = c.charpoly := charpoly_eq_of_conj hdetL hcox
    have h2 : (toReal c).charpoly = coxPoly ℝ B := by
      rw [toReal, Matrix.charpoly_map, ← h1]; rfl
    rw [h2]; exact sd.simple
  have hyE : toReal c *ᵥ y = sd.ρ • y := by
    rw [hc, toReal_mul, toReal_mul, hy, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hR1,
      Matrix.mul_one, ← mulVec_mulVec, sd.yp_eig, mulVec_smul]
  have hy0 : y ≠ 0 := by
    intro h0
    have := hLy; rw [h0, mulVec_zero] at this
    have hp := sd.yp_pos ⟨0, Fin.pos_iff_nonempty.2 ⟨a⟩⟩
    rw [← this] at hp; simp at hp
  have hEP : ellP sd ᵥ* toReal (coxeter B) = sd.ρ • ellP sd := by
    ext i
    have := ellP_coxeter hskew hup sd (Pi.single i 1)
    rw [dotProduct_mulVec] at this
    simpa [dotProduct, Pi.single_apply] using this
  have hℓE : (toReal c)ᵀ *ᵥ ℓ = sd.ρ • ℓ := by
    rw [mulVec_transpose, hc, toReal_mul, toReal_mul, hℓ, vecMul_vecMul,
      show toReal L * (toReal Li * toReal (coxeter B) * toReal L) = toReal (coxeter B) * toReal L by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR1, Matrix.one_mul],
      ← vecMul_vecMul, hEP, smul_vecMul]
  have hℓy : ℓ ⬝ᵥ y = ellP sd ⬝ᵥ sd.yp := by
    rw [hℓ, ← dotProduct_mulVec, hLy]
  have hpos : 0 < ellP sd ⬝ᵥ sd.yp := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hℓ0 : ℓ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hℓy; linarith
  have hℓy0 : ℓ ⬝ᵥ y ≠ 0 := by rw [hℓy]; exact hpos.ne'
  have key := K_le (B := quiverOfGram U) hβ' (ρ := sd.ρ) (by rw [hcU]; exact hsimple) (y := y) (ℓ := ℓ)
    (by rw [hcU]; exact hyE) hy0 (by rw [hcU]; exact hℓE) hℓ0 hℓy0 a a
  rw [hcU] at key
  have hyU : y ᵥ* toReal U = ellM sd ᵥ* toReal L := by
    have hG : toReal U = (toReal L)ᵀ * toReal (companion B) * toReal L := by
      rw [← hgram, toReal_mul, toReal_mul, toReal_transpose]
    rw [hG, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hLy]
    rfl
  rw [hyU, hℓy, hℓ, vecMul_toReal_apply, vecMul_toReal_apply] at key
  exact key

/-! ### The wall ratio from the computed functionals -/

/-- **The wall ratio in input terms.** Suppose the descent functional is `ψ = s λ₊ + s⁻¹ λ₋` with
`λ₊ = κ₊ (ℓ⁺ ∘ L)` and `λ₋ = κ₋ (ℓ⁻ ∘ L)` (left eigenfunctionals of `c_U`, as at a seed order), and
`ψ = η (φ_u ∘ L)`. Then `u |ℓ⁻(L e_a)| / |ℓ⁺(L e_a)| = |λ₋(e_a)| / (s² |λ₊(e_a)|)`. -/
theorem r_eq (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U) {s η u κp κm : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hu : 0 < u) {ψ lp lm : Fin n → ℝ}
    (hlp : ∀ v, ev lp v = κp * ev (ellP sd) (L *ᵥ v)) (hlm : ∀ v, ev lm v = κm * ev (ellM sd) (L *ᵥ v))
    (hψdef : ∀ v, ev ψ v = s * ev lp v + s⁻¹ * ev lm v)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) (a : Fin n)
    (hP : ev (ellP sd) (L *ᵥ simple a) ≠ 0) (hM : ev (ellM sd) (L *ᵥ simple a) ≠ 0) :
    u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| =
      |ev lm (simple a)| / (s ^ 2 * |ev lp (simple a)|) := by
  have hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hU hgram
    show reflProd (cartan B) simple * L = _
    rwa [cartan_eq_companion_add hskew hup]
  have hphi : ∀ x : Vec n, ev (phiU sd u) x = ev (ellP sd) x - u * ev (ellM sd) x := by
    intro x
    simp only [phiU, pF, qF, ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  -- the linear identity `A P(v) + C M(v) = 0`
  have hlin : ∀ v : Vec n, (s * κp - η) * ev (ellP sd) (L *ᵥ v) +
      (s⁻¹ * κm + η * u) * ev (ellM sd) (L *ᵥ v) = 0 := by
    intro v
    have h := hψ v
    rw [hψdef, hlp, hlm, hphi] at h
    linarith
  -- the Coxeter equivariance at `L e_a`
  have hρ1 := sd.one_lt
  set x := L *ᵥ simple a with hx
  have hΦx : L *ᵥ (reflProd (U + Uᵀ) simple *ᵥ simple a) = coxeter B *ᵥ x := by
    rw [hx, mulVec_mulVec, mulVec_mulVec, hcox]
  have hevP : ev (ellP sd) (coxeter B *ᵥ x) = sd.ρ * ev (ellP sd) x := by
    rw [ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, ellP_coxeter hskew hup sd]
  have hevM : ev (ellM sd) (coxeter B *ᵥ x) = sd.ρ⁻¹ * ev (ellM sd) x := by
    rw [ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, ellM_coxeter hskew hup sd]
  have h1 := hlin (simple a)
  have h2 := hlin (reflProd (U + Uᵀ) simple *ᵥ simple a)
  rw [hΦx, hevP, hevM] at h2
  rw [← hx] at h1
  set P := ev (ellP sd) x
  set M := ev (ellM sd) x
  set A := s * κp - η
  set C := s⁻¹ * κm + η * u
  have hρne : sd.ρ⁻¹ ≠ sd.ρ := by
    intro h
    have : sd.ρ * sd.ρ = 1 := by
      have hρ0 : sd.ρ ≠ 0 := by linarith
      field_simp at h; linarith
    nlinarith
  have hC : C = 0 := by
    have e : C * M * (sd.ρ⁻¹ - sd.ρ) = 0 := by linear_combination h2 - sd.ρ * h1
    rcases mul_eq_zero.1 e with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hM
    · exact absurd (sub_eq_zero.1 h) hρne
  have hA : A = 0 := by
    have e : A * P = 0 := by rw [hC, zero_mul, add_zero] at h1; exact h1
    rcases mul_eq_zero.1 e with h | h
    · exact h
    · exact absurd h hP
  -- `η = s κ₊`, `η u = -s⁻¹ κ₋`
  have hη' : η = s * κp := by simp only [A] at hA; linarith
  have hu' : η * u = -(s⁻¹ * κm) := by simp only [C] at hC; linarith
  have hκp : 0 < κp := by
    rw [hη'] at hη; exact pos_of_mul_pos_right hη hs.le
  have hsu : s ^ 2 * κp * u = -κm := by
    have : s * (η * u) = -κm := by rw [hu']; field_simp
    rw [hη'] at this; nlinarith
  have hκm : κm < 0 := by
    have : 0 < s ^ 2 * κp * u := by positivity
    linarith
  have hlm' : |ev lm (simple a)| = s ^ 2 * κp * u * |M| := by
    rw [hlm, ← hx, abs_mul, abs_of_neg hκm, ← hsu]
  have hlp' : |ev lp (simple a)| = κp * |P| := by
    rw [hlp, ← hx, abs_mul, abs_of_pos hκp]
  have hPa : 0 < |P| := abs_pos.2 hP
  rw [hlm', hlp']
  field_simp

/-! ### The caps from bounds on the computed functionals -/

/-- **ACCEL-R at a good grid value, with caps from the input data.** The descent functional is
`ψ = s λ₊ + s⁻¹ λ₋` with `1 ≤ s ≤ R`, and the computed eigenfunctionals satisfy
`lo ≤ |λ±(e_a)| ≤ hi`. The order frame `U` has entries bounded by `β'`. Then ACCEL-R from the transported
standard basis reaches the simple system within `n·log₂ B + n·ubd(n, B)·(n·log₂ B + 1)` macro-steps, for
every natural `B` with `√(Kc n β')·(√(R²·hi/lo) + √(hi/lo)) ≤ min(δ, 2)·√(νlow)·B`. -/
theorem accel_input (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β β' : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hβ' : ∀ i j, |quiverOfGram U i j| ≤ β')
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {s R η u δ κp κm : ℝ} (hs1 : 1 ≤ s) (hsR : s ≤ R) (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    {ψ lp lm : Fin n → ℝ}
    (hlp : ∀ v, ev lp v = κp * ev (ellP sd) (L *ᵥ v)) (hlm : ∀ v, ev lm v = κm * ev (ellM sd) (L *ᵥ v))
    (hψdef : ∀ v, ev ψ v = s * ev lp v + s⁻¹ * ev lm v)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    {lo hi : ℝ} (hlo : 0 < lo)
    (hlpb : ∀ a, lo ≤ |ev lp (simple a)| ∧ |ev lp (simple a)| ≤ hi)
    (hlmb : ∀ a, lo ≤ |ev lm (simple a)| ∧ |ev lm (simple a)| ≤ hi)
    {Bn : ℕ}
    (hBn : Real.sqrt (Kc n β') * (Real.sqrt (R ^ 2 * hi / lo) + Real.sqrt (hi / lo)) ≤
      min δ 2 * Real.sqrt (nuLow n (wT n β)) * Bn) :
    ∃ (w0 : Mat n) (Γ' : St B (phiU sd u)) (c t d : ℕ) (s' : Bool),
      Call (sysUG B (phiU sd u)) (fun r => ubd r Bn) Finset.univ
        ⟨fun a => L *ᵥ normPos ψ (simple a), TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU
          hroots hgenL hη hu (fun x hx => by have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith)
          hψ⟩ Γ' c t d s' ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) := by
  have hs : 0 < s := by linarith
  have hR : 0 < R := by linarith
  have hhi : 0 < hi := lt_of_lt_of_le hlo (le_trans (hlpb i0).1 (hlpb i0).2)
  have hne : ∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0 ∧ ev (ellM sd) (L *ᵥ simple a) ≠ 0 := by
    intro a
    constructor
    · intro h0
      have := (hlpb a).1; rw [hlp, h0, mul_zero, abs_zero] at this; linarith
    · intro h0
      have := (hlmb a).1; rw [hlm, h0, mul_zero, abs_zero] at this; linarith
  have hrlo : 0 < lo / (R ^ 2 * hi) := by positivity
  have hr : ∀ a, lo / (R ^ 2 * hi) ≤ u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ∧
      u * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ≤ hi / lo := by
    intro a
    rw [r_eq hskew hup sd hgram hU hs hη hu hlp hlm hψdef hψ a (hne a).1 (hne a).2]
    obtain ⟨hp1, hp2⟩ := hlpb a
    obtain ⟨hm1, hm2⟩ := hlmb a
    have hpa : 0 < |ev lp (simple a)| := lt_of_lt_of_le hlo hp1
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have hs2R : s ^ 2 ≤ R ^ 2 := by nlinarith
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul hs2R hp2 hpa.le (by positivity)
      have h2 : lo * (R ^ 2 * hi) ≤ |ev lm (simple a)| * (R ^ 2 * hi) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) hlo]
      have := mul_le_mul hs2 hp1 hlo.le (by positivity)
      nlinarith
  have hinv : 1 / Real.sqrt (lo / (R ^ 2 * hi)) = Real.sqrt (R ^ 2 * hi / lo) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  refine accel_caps hskew hup hconn hwild sd i0 hβ hgram hU hroots hgenL hη hu hδ hgood hψ hne hrlo
    (fun a => K_transport hskew hup hconn hwild sd hgram hU hβ' a) hr ?_
  rw [hinv]; exact hBn

end Accel

end QuiverMutation
