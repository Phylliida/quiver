import QuiverMutation.SmallCancel.Twist
import QuiverMutation.Tang.MembershipJ

/-!
# Theorem J (SC-M6, group side)

`docs/small-cancellation/BLUEPRINT-SC.md`, §1.2. `F₂ = F(α, β)` (`FreeGroup (Fin 2)`) is the even subgroup of
`J = C₂ * C₂ * C₂` via `iota : α ↦ t₁t₀, β ↦ t₂t₀`; conjugation by `t₀` restricts to `θ` (`iota_theta`).

For `G = ⟨Fin k | rels⟩`, `K = G * ⟨x⟩` (generators `Fin (k + 1)`) and words `hF g ∈ F₂` with
`iota (hF g) = ψ g` for a hom `ψ : F(Fin (k+1)) → J` under which `K` embeds (`hEmb`), put
`R'_j = r_j(hF)`, `𝒯' = [α, β, R'_j, αR'_j, βR'_j]` and `N' = ⟨⟨θ(g) g : g ∈ 𝒯'⟩⟩`.

**`theoremJ`**: `IsTrivial rels u ↔ [h_x, u(hF)] ∈ N'`.
-/

namespace SmallCancel.TheoremJ

open SmallCancel SmallCancel.Embed Tang Monoid WordProblem
open scoped commutatorElement

/-- Words over `{α, β}`. -/
abbrev W2 := AWord (Fin 2)

/-- `iota : α ↦ t₁t₀, β ↦ t₂t₀`. -/
def iota : FreeGroup (Fin 2) →* J := FreeGroup.lift fun a => tJ a.succ * tJ 0

theorem tJ_mul_self (i : Fin 3) : tJ i * tJ i = 1 := by
  rw [tJ, ← map_mul]
  have : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : C2) = 1 := by decide
  rw [this, map_one]

theorem tJ_inv (i : Fin 3) : (tJ i)⁻¹ = tJ i := inv_eq_of_mul_eq_one_right (tJ_mul_self i)

/-- Conjugation by `t₀` restricts to `θ`. -/
theorem iota_theta (w : FreeGroup (Fin 2)) : iota (thetaA w) = tJ 0 * iota w * tJ 0 := by
  have : iota.comp thetaA = (MulAut.conj (tJ 0)).toMonoidHom.comp iota := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    simp only [MonoidHom.comp_apply, thetaA_of, map_inv, iota, FreeGroup.lift_apply_of,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, tJ_inv]
    simp only [mul_assoc, tJ_mul_self, mul_one]
  rw [← MonoidHom.comp_apply, this, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    tJ_inv]

/-- `e_a`: `0 ↦ 1`, `1 ↦ α`, `2 ↦ β` (so that `iota e_a = t_a t₀`). -/
def eW (a : Fin 3) : W2 := if h : a = 0 then [] else [(a.pred h, true)]

theorem iota_eW (a : Fin 3) : iota (FreeGroup.mk (eW a)) = tJ a * tJ 0 := by
  by_cases h : a = 0
  · subst h; simp [eW, tJ_mul_self]; rfl
  · simp only [eW, h, dite_false]
    show iota (FreeGroup.of (a.pred h)) = _
    rw [iota, FreeGroup.lift_apply_of, Fin.succ_pred]

/-- The `F₂`-word of an even word over `{0,1,2}`: `t_a t_b = e_a e_b⁻¹`. -/
def pairW : List (Fin 3) → W2
  | a :: b :: w => eW a ++ invA (eW b) ++ pairW w
  | _ => []

theorem iota_pairW : ∀ (n : ℕ) (w : List (Fin 3)), w.length = 2 * n →
    iota (FreeGroup.mk (pairW w)) = hJ w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; rfl
  | succ n ih =>
    intro w hw
    match w, hw with
    | a :: b :: w, hw =>
      rw [pairW, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, mk_invA, map_inv, iota_eW,
        iota_eW, ih w (by simp at hw; omega)]
      show _ = tJ a * (tJ b * hJ w)
      simp only [mul_inv_rev, tJ_inv, mul_assoc]
      rw [← mul_assoc (tJ 0) (tJ 0), tJ_mul_self, one_mul]

/-! ### The data of Theorem J -/

variable {k : ℕ} (rels : List (Word k)) (hF : Fin (k + 1) → W2)

/-- `σ : g ↦ hF g`. -/
def sigma : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin 2) := FreeGroup.lift fun g => FreeGroup.mk (hF g)

/-- The substituted word. -/
def substJ (w : Word (k + 1)) : W2 := w.flatMap fun p => if p.2 then hF p.1 else invA (hF p.1)

theorem mk_substJ (w : Word (k + 1)) : FreeGroup.mk (substJ hF w) = sigma hF (FreeGroup.mk w) := by
  rw [sigma, lift_mk_eq_evalW]
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    rw [substJ, List.flatMap_cons, ← FreeGroup.mul_mk, ← substJ, ih, evalW_cons]
    cases b <;> simp [mk_invA]

/-- `R'_j = r_j(hF)`. -/
def relJW (r : Word k) : W2 := substJ hF (liftW r)

/-- `𝒯' = [α, β] ++ [R'_j, αR'_j, βR'_j]_j`. -/
def TLJ : List W2 :=
  [(0, true)] :: [(1, true)] :: rels.flatMap fun r =>
    [relJW hF r, (0, true) :: relJW hF r, (1, true) :: relJW hF r]

/-- `[h_x, u(hF)]`. -/
def commJW (u : Word k) : W2 :=
  hF (Fin.last k) ++ substJ hF (liftW u) ++ invA (hF (Fin.last k)) ++ invA (substJ hF (liftW u))

theorem length_TLJ : (TLJ rels hF).length = 3 * rels.length + 2 := by
  simp only [TLJ, List.length_cons, List.length_flatMap, List.length_nil]
  induction rels with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem hasGensJ_TLJ : HasGensJ (TLJ rels hF) := by
  intro q
  fin_cases q <;> simp [TLJ]

/-- `λ : F(Fin k) → F(Fin (k+1))` along `castSucc`. -/
def lam : FreeGroup (Fin k) →* FreeGroup (Fin (k + 1)) := FreeGroup.lift fun j => FreeGroup.of j.castSucc

theorem lam_mk (u : Word k) : lam (FreeGroup.mk u) = FreeGroup.mk (liftW u) := by
  rw [lam, lift_mk_eq_evalW, mk_eq_evalW_of]
  induction u with
  | nil => rfl
  | cons p u ih =>
    rcases p with ⟨i, b⟩
    simp only [liftW, List.map_cons, evalW_cons] at ih ⊢; rw [ih]

theorem mk_commJW (u : Word k) :
    FreeGroup.mk (commJW hF u) =
      ⁅sigma hF (FreeGroup.of (Fin.last k)), sigma hF (lam (FreeGroup.mk u))⁆ := by
  rw [commutatorElement_def, commJW, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    mk_invA, mk_invA, mk_substJ, lam_mk]
  simp only [sigma, FreeGroup.lift_apply_of]

/-! ### `x` commutes with no nontrivial element of `G` in `G * ⟨x⟩` -/

section FreeProd

variable {G : Type*} [Group G]

/-- Left multiplication on the `false` copy. -/
def Tg (g : G) : Equiv.Perm (Bool × G) where
  toFun p := (p.1, if p.1 then p.2 else g * p.2)
  invFun p := (p.1, if p.1 then p.2 else g⁻¹ * p.2)
  left_inv p := by rcases p with ⟨b, h⟩; cases b <;> simp
  right_inv p := by rcases p with ⟨b, h⟩; cases b <;> simp

def Th : G →* Equiv.Perm (Bool × G) where
  toFun := Tg
  map_one' := by ext ⟨b, h⟩ <;> cases b <;> simp [Tg]
  map_mul' g g' := by ext ⟨b, h⟩ <;> cases b <;> simp [Tg, mul_assoc]

/-- The swap of the copies. -/
def Xp : Equiv.Perm (Bool × G) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem comm_Xp_Th (g : G) (h1 : ⁅(Xp : Equiv.Perm (Bool × G)), Th g⁆ = 1) : g = 1 := by
  have := congrArg (fun f : Equiv.Perm (Bool × G) => f (false, 1)) h1
  simpa [commutatorElement_def, Xp, Th, Tg, Equiv.Perm.inv_def] using this

end FreeProd

/-- `[x, u] ∈ ⟨⟨rels⟩⟩` in `F(Fin (k+1))` implies `u = 1` in `G`. -/
theorem isTrivial_of_comm (u : Word k)
    (h : ⁅FreeGroup.of (Fin.last k), lam (FreeGroup.mk u)⁆ ∈
      Subgroup.normalClosure (relSet (liftRels rels))) : IsTrivial rels u := by
  let G := PresentedGroup (relSet rels)
  let ρ : FreeGroup (Fin (k + 1)) →* Equiv.Perm (Bool × G) :=
    FreeGroup.lift (Fin.lastCases Xp fun j => Th (PresentedGroup.of j))
  have hrl : ρ.comp lam = Th.comp (PresentedGroup.mk (relSet rels)) := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    simp only [MonoidHom.comp_apply, lam, FreeGroup.lift_apply_of, ρ, Fin.lastCases_castSucc]
    rfl
  have hker : Subgroup.normalClosure (relSet (liftRels rels)) ≤ ρ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨_, hr, rfl⟩
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← lam_mk, ← MonoidHom.comp_apply, hrl,
      MonoidHom.comp_apply, mk_relSet_eq_one rels ⟨r, hr', rfl⟩, map_one]
  have h1 := hker h
  rw [MonoidHom.mem_ker, map_commutatorElement, ← MonoidHom.comp_apply ρ lam, hrl, MonoidHom.comp_apply,
    FreeGroup.lift_apply_of] at h1
  simp only [ρ, Fin.lastCases_last] at h1
  rw [isTrivial_iff_mk]
  exact comm_Xp_Th _ h1

/-! ### Theorem J -/

theorem relJW_mem (r : Word k) (hr : r ∈ rels) : relJW hF r ∈ TLJ rels hF := by
  simp only [TLJ, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr ⟨r, hr, by simp⟩)

/-- **Theorem J.** -/
theorem theoremJ (ψ : FreeGroup (Fin (k + 1)) →* J)
    (hψ : ∀ g, iota (FreeGroup.mk (hF g)) = ψ (FreeGroup.of g))
    (hEmb : ∀ w, ψ w ∈ Subgroup.normalClosure (ψ '' relSet (liftRels rels)) →
      w ∈ Subgroup.normalClosure (relSet (liftRels rels)))
    (u : Word k) : IsTrivial rels u ↔ FreeGroup.mk (commJW hF u) ∈ NsubJ (TLJ rels hF) := by
  have hισ : iota.comp (sigma hF) = ψ := FreeGroup.ext_hom _ _ fun g => by
    rw [MonoidHom.comp_apply, sigma, FreeGroup.lift_apply_of, hψ]
  constructor
  · -- (⟹) the substituted relators are central modulo `N'`
    intro hu
    let π := QuotientGroup.mk' (NsubJ (TLJ rels hF))
    have hcent : ∀ r ∈ rels, π (FreeGroup.mk (relJW hF r)) ∈ Subgroup.center _ := by
      intro r hr
      set R := FreeGroup.mk (relJW hF r) with hR
      have hθ : ∀ w ∈ TLJ rels hF, π (thetaA (FreeGroup.mk w)) * π (FreeGroup.mk w) = 1 := by
        intro w hw
        rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h0 := hθ _ (relJW_mem rels hF r hr)
      have hq : ∀ q : Fin 2, Commute (π (FreeGroup.of q)) (π R) := by
        intro q
        have hmem : (q, true) :: relJW hF r ∈ TLJ rels hF := by
          simp only [TLJ, List.mem_cons, List.mem_flatMap]
          refine Or.inr (Or.inr ⟨r, hr, ?_⟩)
          fin_cases q <;> simp
        have h1 := hθ _ hmem
        have hR' : π (thetaA R) = (π R)⁻¹ := eq_inv_of_mul_eq_one_left h0
        rw [mk_cons] at h1
        simp only [map_mul] at h1
        rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, thetaA_of, ← hR, map_inv, hR'] at h1
        -- `a⁻¹ R⁻¹ a R = 1`
        show π (FreeGroup.of q) * π R = π R * π (FreeGroup.of q)
        have : (π (FreeGroup.of q))⁻¹ * (π R)⁻¹ * (π (FreeGroup.of q) * π R) = 1 := by
          rw [← h1]; group
        calc π (FreeGroup.of q) * π R
            = π R * π (FreeGroup.of q) * ((π (FreeGroup.of q))⁻¹ * (π R)⁻¹ *
                (π (FreeGroup.of q) * π R)) := by group
          _ = π R * π (FreeGroup.of q) := by rw [this, mul_one]
      rw [Subgroup.mem_center_iff]
      intro z
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ z
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of q => exact (hq q).eq
      | inv_of q h => rw [map_inv]; exact ((hq q).inv_left).eq
      | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    let C : Subgroup (FreeGroup (Fin k)) := (Subgroup.center _).comap (π.comp ((sigma hF).comp lam))
    have hC : Subgroup.normalClosure (relSet rels) ≤ C := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      show π (sigma hF (lam (FreeGroup.mk r))) ∈ _
      rw [lam_mk, ← mk_substJ]
      exact hcent r hr
    have hu' : π (sigma hF (lam (FreeGroup.mk u))) ∈ Subgroup.center _ := hC hu
    rw [mk_commJW, ← QuotientGroup.eq_one_iff (N := NsubJ (TLJ rels hF))]
    show π _ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.1 hu' _
  · -- (⟸) `N'` dies in `Q = J / ⟨⟨r(h)⟩⟩`
    intro h
    set NQ := Subgroup.normalClosure (ψ '' relSet (liftRels rels)) with hNQ
    let ι' : FreeGroup (Fin 2) →* J ⧸ NQ := (QuotientGroup.mk' NQ).comp iota
    have hτ : ∀ w, ι' (thetaA w) = QuotientGroup.mk (tJ 0) * ι' w * QuotientGroup.mk (tJ 0) := by
      intro w
      simp only [ι', MonoidHom.comp_apply, iota_theta, QuotientGroup.mk'_apply, QuotientGroup.mk_mul]
    have hkey : ∀ g a : FreeGroup (Fin 2), thetaA a * a = 1 → ι' g = ι' a → ι' (thetaA g * g) = 1 := by
      intro g a ha hg
      rw [map_mul, hτ, hg, ← hτ, ← map_mul, ha, map_one]
    have hισ' : ∀ w, ι' (sigma hF w) = QuotientGroup.mk (ψ w) := fun w => by
      show QuotientGroup.mk (iota (sigma hF w)) = _
      rw [← MonoidHom.comp_apply iota (sigma hF), hισ]
    have hR1 : ∀ r ∈ rels, ι' (FreeGroup.mk (relJW hF r)) = 1 := by
      intro r hr
      rw [relJW, mk_substJ, hισ', QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨_, ⟨liftW r, List.mem_map_of_mem hr, rfl⟩, rfl⟩
    have hlet : ∀ q : Fin 2, thetaA (FreeGroup.of q) * FreeGroup.of q = 1 := fun q => by
      rw [thetaA_of, inv_mul_cancel]
    have hle : NsubJ (TLJ rels hF) ≤ ι'.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨g, ⟨w, hw, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [TLJ, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | ⟨r, hr, hw | hw | hw⟩
      · exact hkey _ _ (hlet 0) rfl
      · exact hkey _ _ (hlet 1) rfl
      · subst hw; exact hkey _ 1 (by simp) (by rw [hR1 r hr, map_one])
      · subst hw
        exact hkey _ (FreeGroup.of 0) (hlet 0) (by rw [mk_cons, map_mul, hR1 r hr, mul_one]; rfl)
      · subst hw
        exact hkey _ (FreeGroup.of 1) (hlet 1) (by rw [mk_cons, map_mul, hR1 r hr, mul_one]; rfl)
    have h1 := hle h
    rw [MonoidHom.mem_ker, mk_commJW, ← map_commutatorElement (sigma hF), hισ',
      QuotientGroup.eq_one_iff, map_commutatorElement] at h1
    refine isTrivial_of_comm rels u (hEmb _ ?_)
    rw [map_commutatorElement]
    exact h1

end SmallCancel.TheoremJ
