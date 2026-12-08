import QuiverMutation.SignCoh.Series

/-!
# The structure group (MI.md §A)

An element of the group `G B S` is a family `Φ = (Φ_m)_{m ∈ ℤⁿ}` of ℚ-linear maps of `PS n`: `Φ_m` is the action of a
Poisson automorphism `φ` of the principal-extension torus on `x^m · PS n`, i.e. `φ(F x^m) = Φ_m(F) x^m`. The group
law is pointwise composition, so the group is a subgroup of the units of the ring `OpFam n`.

Conditions (`IsGElt B S Φ`):
* `unip`: `1 − Φ_m` raises the total degree;
* `mult`: `Φ_{m+m'}(F G) = Φ_m(F) Φ_{m'}(G)`;
* `tfix`: `Φ_m(y^b F) = y^b Φ_{m + B b}(F)` (`φ` fixes `t^b = y^b x^{−Bb}`);
* `poisson`: `Φ_{m+m'}(wbr m m' F G) = wbr m m' (Φ_m F) (Φ_{m'} G)`;
* `supp`: the monomials of `U_m = Φ_m(1)` other than `1` have exponents in `S`.

`coeff_act`: `Φ_m` is determined by the `U_m`: `coeff c (Φ_m F) = Σ_{b+e=c} F_b · coeff e (U_{m+Bb})`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- The weight lattice of the `x`-variables. -/
abbrev Wt (n : ℕ) := Fin n → ℤ

/-- Weight-indexed families of operators; a ring under pointwise composition. -/
abbrev OpFam (n : ℕ) := Wt n → Module.End ℚ (PS n)

/-- The monomial `y^b`. -/
noncomputable abbrev ym (b : Fin n →₀ ℕ) : PS n := monomial b 1

/-- The weight shift `B b`. -/
def bsh (B : Mat n) (b : Fin n →₀ ℕ) : Wt n := B.mulVec (toL b)

lemma bsh_add (B : Mat n) (a b : Fin n →₀ ℕ) : bsh B (a + b) = bsh B a + bsh B b := by
  simp [bsh, Matrix.mulVec_add]

@[simp] lemma bsh_zero (B : Mat n) : bsh B 0 = 0 := by simp [bsh]

/-- A set of exponents closed under addition. -/
def AddClosed (S : Set (Fin n →₀ ℕ)) : Prop := ∀ a b, a ∈ S → b ∈ S → a + b ∈ S

/-- `F` is supported in `S ∪ {0}`. -/
def SuppIn (S : Set (Fin n →₀ ℕ)) (F : PS n) : Prop := ∀ a, a ≠ 0 → coeff a F ≠ 0 → a ∈ S

/-- The conditions defining the structure group. -/
structure IsGElt (B : Mat n) (S : Set (Fin n →₀ ℕ)) (Φ : OpFam n) : Prop where
  unip : ∀ m, IsRaise (1 - Φ m)
  mult : ∀ m m' F G, Φ (m + m') (F * G) = Φ m F * Φ m' G
  tfix : ∀ m b F, Φ m (ym b * F) = ym b * Φ (m + bsh B b) F
  poisson : ∀ m m' F G, Φ (m + m') (wbr B m m' F G) = wbr B m m' (Φ m F) (Φ m' G)
  supp : ∀ m, SuppIn S (Φ m 1)

namespace IsGElt

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ Ψ : OpFam n}

lemma cont (h : IsGElt B S Φ) (m : Wt n) : IsCont (Φ m) := isCont_of_isRaise_one_sub (h.unip m)

lemma coeff_one_zero (h : IsGElt B S Φ) (m : Wt n) : coeff 0 (Φ m 1) = 1 := by
  have := h.unip m 0 1 (DegGe.of_zero 1)
  by_contra hne
  have h0 := this 0 (by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [show coeff (0 : Fin n →₀ ℕ) (1 : PS n) = 1 by simp]
    exact sub_ne_zero.2 (Ne.symm hne))
  simp at h0

end IsGElt

/-- Sum over the antidiagonal of `c` as a sum over the low exponents. -/
lemma sum_antidiagonal_eq_low (c : Fin n →₀ ℕ) (N : ℕ) (hN : tdeg c ≤ N) (g : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → ℚ) :
    ∑ p ∈ antidiagonal c, g p.1 p.2 = ∑ b ∈ lowExps n N, if b ≤ c then g b (c - b) else 0 := by
  classical
  have himg : (antidiagonal c).image Prod.fst ⊆ lowExps n N := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    rw [mem_antidiagonal] at hp
    rw [mem_lowExps]
    have : tdeg p.1 ≤ tdeg c := by rw [← hp, map_add]; omega
    omega
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [if_pos (by rw [← hp]; exact le_self_add)]
      congr 1; rw [← hp]; simp
    · intro p hp q hq hpq
      rw [mem_coe, mem_antidiagonal] at hp hq
      ext1
      · exact hpq
      · rw [← hp] at hq; simp only [hpq] at hq; exact (add_left_cancel hq).symm
  · intro b _ hb
    rw [if_neg]
    intro hbc
    apply hb
    exact mem_image.2 ⟨(b, c - b), mem_antidiagonal.2 (add_tsub_cancel_of_le hbc), rfl⟩

/-- The action is determined by `U_m = Φ_m(1)`. -/
theorem coeff_act {Φ : OpFam n} (hc : ∀ m, IsCont (Φ m)) {B : Mat n}
    (htf : ∀ m b F, Φ m (ym b * F) = ym b * Φ (m + bsh B b) F) (m : Wt n) (F : PS n)
    (c : Fin n →₀ ℕ) :
    coeff c (Φ m F) = ∑ p ∈ antidiagonal c, coeff p.1 F * coeff p.2 (Φ (m + bsh B p.1) 1) := by
  have h1 := (hc m).eqUpTo (trunc_eqUpTo (tdeg c) F) c le_rfl
  rw [← h1, sum_antidiagonal_eq_low c (tdeg c) le_rfl
    (fun b e => coeff b F * coeff e (Φ (m + bsh B b) 1))]
  simp only [trunc, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show monomial b (coeff b F) = coeff b F • ym b by
    ext e; classical simp [coeff_monomial]]
  rw [map_smul, show ym b = ym b * 1 by rw [mul_one], htf, coeff_smul, coeff_monomial_mul]
  split_ifs <;> simp

namespace IsGElt

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ Ψ : OpFam n}

lemma coeff_apply (h : IsGElt B S Φ) (m : Wt n) (F : PS n) (c : Fin n →₀ ℕ) :
    coeff c (Φ m F) = ∑ p ∈ antidiagonal c, coeff p.1 F * coeff p.2 (Φ (m + bsh B p.1) 1) :=
  coeff_act h.cont h.tfix m F c

/-- `Φ_m` preserves series supported in `S ∪ {0}`. -/
lemma suppIn_apply (h : IsGElt B S Φ) (hS : AddClosed S) (m : Wt n) {F : PS n} (hF : SuppIn S F) :
    SuppIn S (Φ m F) := by
  intro c hc0 hc
  rw [h.coeff_apply] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  have h1 : coeff p.1 F ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff p.2 (Φ (m + bsh B p.1) 1) ≠ 0 := right_ne_zero_of_mul hne
  rw [← hp]
  by_cases hp1 : p.1 = 0
  · rw [hp1, zero_add]; rw [hp1, zero_add] at hp
    exact h.supp _ _ (by rw [hp]; exact hc0) h2
  · by_cases hp2 : p.2 = 0
    · rw [hp2, add_zero]; exact hF _ hp1 h1
    · exact hS _ _ (hF _ hp1 h1) (h.supp _ _ hp2 h2)

/-- `1 − Φ_m` maps series supported in `S ∪ {0}` to series supported in `S`. -/
lemma suppIn_one_sub (h : IsGElt B S Φ) (hS : AddClosed S) (m : Wt n) {F : PS n} (hF : SuppIn S F) :
    ∀ c, coeff c ((1 - Φ m) F) ≠ 0 → c ∈ S := by
  classical
  intro c hc
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, h.coeff_apply] at hc
  have hcF : coeff c F = ∑ p ∈ antidiagonal c, coeff p.1 F * (if p.2 = 0 then 1 else 0) := by
    rw [Finset.sum_eq_single (c, 0)]
    · simp
    · intro p hp hpc
      rw [mem_antidiagonal] at hp
      rw [if_neg, mul_zero]
      intro h2; apply hpc; rw [h2, add_zero] at hp; ext1 <;> simp [hp, h2]
    · intro hc'; exact absurd (mem_antidiagonal.2 (add_zero c)) hc'
  rw [hcF, ← Finset.sum_sub_distrib] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  rw [← mul_sub] at hne
  have h1 : coeff p.1 F ≠ 0 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  by_cases he : p.2 = 0
  · exfalso; apply h2; rw [if_pos he, he, h.coeff_one_zero, sub_self]
  · rw [if_neg he, zero_sub, neg_ne_zero] at h2
    have hS2 := h.supp _ _ he h2
    rw [← hp]
    by_cases hb0 : p.1 = 0
    · rw [hb0, zero_add]; exact hS2
    · exact hS _ _ (hF _ hb0 h1) hS2

/-- Closure under composition. -/
lemma mul (hΦ : IsGElt B S Φ) (hΨ : IsGElt B S Ψ) (hS : AddClosed S) : IsGElt B S (Φ * Ψ) where
  unip m := by
    intro d F hF
    have e : (1 - (Φ * Ψ) m) F = (1 - Φ m) F + Φ m ((1 - Ψ m) F) := by
      simp only [Pi.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply, map_sub]
      abel
    rw [e]
    exact (hΦ.unip m d F hF).add (hΦ.cont m _ _ (hΨ.unip m d F hF))
  mult m m' F G := by
    simp only [Pi.mul_apply, Module.End.mul_apply, hΨ.mult, hΦ.mult]
  tfix m b F := by
    simp only [Pi.mul_apply, Module.End.mul_apply, hΨ.tfix, hΦ.tfix]
  poisson m m' F G := by
    simp only [Pi.mul_apply, Module.End.mul_apply, hΨ.poisson, hΦ.poisson]
  supp m := by
    simp only [Pi.mul_apply, Module.End.mul_apply]
    exact hΦ.suppIn_apply hS m (hΨ.supp m)

lemma one : IsGElt B S (1 : OpFam n) where
  unip m := by intro d F _; simpa using (DegGe.zero : DegGe tdeg (d + 1) (0 : PS n))
  mult m m' F G := by simp
  tfix m b F := by simp
  poisson m m' F G := by simp
  supp m := by
    intro a ha h; exfalso; apply h; classical simp [coeff_one, ha]

/-- The Neumann inverse is again a group element. -/
lemma nInv (hΦ : IsGElt B S Φ) (hS : AddClosed S) : IsGElt B S (fun m => nInv (Φ m)) := by
  have hr : ∀ m, Φ m * SignCoh.nInv (Φ m) = 1 := fun m => nInv_right (hΦ.unip m)
  have hl : ∀ m, SignCoh.nInv (Φ m) * Φ m = 1 := fun m => nInv_left (hΦ.unip m)
  have inj : ∀ m {F G : PS n}, Φ m F = Φ m G → F = G := fun m F G hFG => by
    have := congrArg (SignCoh.nInv (Φ m)) hFG
    rwa [← Module.End.mul_apply, hl, ← Module.End.mul_apply, hl] at this
  have rinv : ∀ m F, Φ m (SignCoh.nInv (Φ m) F) = F := fun m F => by
    rw [← Module.End.mul_apply, hr]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m d F hF
    have e : (1 - SignCoh.nInv (Φ m)) F = -dsum fun k => if k = 0 then 0 else ((1 - Φ m) ^ k) F := by
      ext c
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, map_neg, SignCoh.nInv,
        LinearMap.coe_mk, AddHom.coe_mk, coeff_dsum]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
    rw [e]
    refine DegGe.neg (DegGe.dsum fun k => ?_)
    split_ifs with hk
    · exact DegGe.zero
    · exact ((hΦ.unip m).pow k d F hF).mono (by omega)
  · intro m m' F G
    apply inj (m + m')
    rw [rinv, hΦ.mult, rinv, rinv]
  · intro m b F
    apply inj m
    rw [rinv, hΦ.tfix, rinv]
  · intro m m' F G
    apply inj (m + m')
    rw [rinv, hΦ.poisson, rinv, rinv]
  · intro m
    -- `nInv (Φ m) 1 = Σ_k (1 − Φ m)^k 1`
    intro c hc0 hc
    simp only [SignCoh.nInv, LinearMap.coe_mk, AddHom.coe_mk, coeff_dsum] at hc
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rcases k with _ | k
    · exfalso; apply hk; classical simp [coeff_one, hc0]
    · have hsupp : ∀ j, SuppIn S (((1 - Φ m : Module.End ℚ (PS n)) ^ j) (1 : PS n)) := by
        intro j
        induction j with
        | zero => intro a ha h; exfalso; apply h; classical simp [coeff_one, ha]
        | succ j ih =>
          intro a _ h
          rw [pow_succ', Module.End.mul_apply] at h
          exact hΦ.suppIn_one_sub hS m ih a h
      rw [pow_succ', Module.End.mul_apply] at hk
      exact hΦ.suppIn_one_sub hS m (hsupp k) c hk

end IsGElt

/-- The unit of `OpFam n` attached to a group element. -/
noncomputable def toUnit {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) :
    (OpFam n)ˣ where
  val := Φ
  inv := fun m => nInv (Φ m)
  val_inv := funext fun m => nInv_right (h.unip m)
  inv_val := funext fun m => nInv_left (h.unip m)

/-- **The structure group** `G B S` (`S` closed under addition). -/
noncomputable def G (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) : Subgroup (OpFam n)ˣ where
  carrier := {u | IsGElt B S u.val}
  mul_mem' {u v} hu hv := hu.mul hv hS
  one_mem' := IsGElt.one
  inv_mem' {u} hu := by
    have e : toUnit hu = u := Units.ext rfl
    have e2 : u⁻¹ = (toUnit hu)⁻¹ := by rw [e]
    show IsGElt B S (u⁻¹ : (OpFam n)ˣ).val
    rw [e2]; exact hu.nInv hS

lemma mem_G {B : Mat n} {S : Set (Fin n →₀ ℕ)} {hS : AddClosed S} {u : (OpFam n)ˣ} :
    u ∈ G B S hS ↔ IsGElt B S u.val := Iff.rfl

end QuiverMutation.SignCoh
