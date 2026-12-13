import QuiverMutation.IceComp.Construct

/-!
# The group side of the lower bound (`ICEC-PROOF.md` Lemmas 8.3, 8.4 (a), (f))

`w_u := [x, ι(u)]` (`commA (xw k) (subst u)`). For a `G`-word `u`:

* `N_of_trivial`: `u = 1` in `G` ⇒ `w_u ∈ N` (Lemma 8.4 (a), (f) ⟹): every `r ∈ R_J` is central in `E = F/N`
  (`θ(r) r, θ(q r) q r ∈ N`), and `ι(u)` lies in the normal closure of `R_J`;
* `trivial_of_N`: `w_u ∈ N` ⇒ `u = 1` in `G` (Lemma 8.4 (f) ⟸ with Lemma 8.3), WITHOUT amalgam normal forms:
  the permutation representation `ρ` of `F` on `B₀ = G × ℤ^Ω` (`d ↦` left multiplication `L_d`, `σ_d ↦` the
  reflection `s_d` of every `⟨d⟩`-coset, `s_d(y) = d^{2κ(y) − 2y_ω} y`, with the twist `κ(g) = [g ≠ 1]` for
  `d_{0'}` only, `σ'_d ↦ s_d L_d`) sends letters to involutions and `R_J` to `1`, hence kills `N`; and
  `ρ(w_u)` moves `(1, 0)` to `(1, 2e_{0'})` when `u ≠ 1`.
-/

namespace IceComp

open Tang QuiverMutation

variable {k : ℕ}

/-! ### Words to group elements -/

lemma mk_single_true {α : Type*} (q : α) : FreeGroup.mk [(q, true)] = FreeGroup.of q := rfl

lemma mk_append {α : Type*} (a b : List (α × Bool)) : FreeGroup.mk (a ++ b) = FreeGroup.mk a * FreeGroup.mk b :=
  (FreeGroup.mul_mk).symm

lemma mk_commA (a b : LW k) :
    FreeGroup.mk (commA a b) = FreeGroup.mk a * FreeGroup.mk b * (FreeGroup.mk a)⁻¹ * (FreeGroup.mk b)⁻¹ := by
  simp only [commA, mk_append, mk_invA]

/-- `ι` as a homomorphism. -/
def iota (k : ℕ) : FreeGroup (Fin k) →* FreeGroup (Ltr k) := FreeGroup.lift fun i => FreeGroup.mk (alw i)

lemma mk_subst (u : WordProblem.Word k) : FreeGroup.mk (subst u) = iota k (FreeGroup.mk u) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [show subst (p :: u) = (if p.2 then alw p.1 else invA (alw p.1)) ++ subst u from rfl, mk_append, ih,
      mk_cons, map_mul]
    congr 1
    rcases p with ⟨i, b⟩
    cases b
    · rw [mk_false, map_inv, iota, FreeGroup.lift_apply_of]
      simp [mk_invA]
    · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, iota, FreeGroup.lift_apply_of]
      rfl

/-! ### `u = 1 ⇒ [x, ι(u)] ∈ N` -/

variable (R : List (WordProblem.Word k))

lemma RJ_mem_TL {r : LW k} (hr : r ∈ RJ R) : r ∈ TL R :=
  List.mem_append_left _ (List.mem_append_right _ hr)

lemma qRJ_mem_TL (q : Ltr k) {r : LW k} (hr : r ∈ RJ R) : (q, true) :: r ∈ TL R :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨q, mem_allL q, List.mem_map.2 ⟨r, hr, rfl⟩⟩)

/-- `E = F/N`. -/
abbrev EQ := FreeGroup (Ltr k) ⧸ NsubJ (TL R)

lemma mkN_eq_one {g : FreeGroup (Ltr k)} (h : g ∈ NsubJ (TL R)) : (QuotientGroup.mk g : EQ R) = 1 :=
  (QuotientGroup.eq_one_iff _).2 h

lemma thetaT_mem {t : LW k} (ht : t ∈ TL R) :
    thetaA (FreeGroup.mk t) * FreeGroup.mk t ∈ NsubJ (TL R) :=
  Subgroup.subset_normalClosure ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- **Lemma 8.4 (a)**: relators of `J` are central in `E`. -/
theorem RJ_central {r : LW k} (hr : r ∈ RJ R) :
    (QuotientGroup.mk (FreeGroup.mk r) : EQ R) ∈ Subgroup.center (EQ R) := by
  set ρ : EQ R := QuotientGroup.mk (FreeGroup.mk r)
  have h1 := mkN_eq_one R (thetaT_mem R (RJ_mem_TL R hr))
  rw [QuotientGroup.mk_mul] at h1
  have hθ : (QuotientGroup.mk (thetaA (FreeGroup.mk r)) : EQ R) = ρ⁻¹ := eq_inv_of_mul_eq_one_left h1
  have hgen : ∀ q : Ltr k, (QuotientGroup.mk (FreeGroup.of q) : EQ R) * ρ =
      ρ * QuotientGroup.mk (FreeGroup.of q) := by
    intro q
    have h2 := mkN_eq_one R (thetaT_mem R (qRJ_mem_TL R q hr))
    rw [mk_cons, map_mul, show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, thetaA_of] at h2
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hθ] at h2
    have : (QuotientGroup.mk (FreeGroup.of q) : EQ R)⁻¹ * ρ⁻¹ * (QuotientGroup.mk (FreeGroup.of q) * ρ) = 1 := by
      rw [← h2]; group
    have := eq_of_inv_mul_eq_one (by rw [← this]; group :
      (ρ * QuotientGroup.mk (FreeGroup.of q))⁻¹ * (QuotientGroup.mk (FreeGroup.of q) * ρ) = 1)
    exact this.symm
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
  induction f using FreeGroup.induction_on with
  | C1 => simp
  | of q => exact hgen q
  | inv_of q h =>
    rw [QuotientGroup.mk_inv]
    exact (Commute.inv_left (h : Commute _ _)).eq
  | mul x y hx hy =>
    rw [QuotientGroup.mk_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- The relators of `J` as elements of `F`. -/
def RJset : Set (FreeGroup (Ltr k)) := {h | ∃ r ∈ RJ R, FreeGroup.mk r = h}

/-- The normal closure of `R_J` in `F` maps into the centre of `E`. -/
theorem nc_RJ_central {g : FreeGroup (Ltr k)} (hg : g ∈ Subgroup.normalClosure (RJset R)) :
    (QuotientGroup.mk g : EQ R) ∈ Subgroup.center (EQ R) := by
  have hle : Subgroup.normalClosure (RJset R) ≤
      (Subgroup.center (EQ R)).comap (QuotientGroup.mk' (NsubJ (TL R))) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, hr, rfl⟩
    exact RJ_central R hr
  exact hle hg

/-- `u = 1` in `G` ⇒ `ι(u)` lies in the normal closure of `R_J`. -/
theorem iota_mem_nc (u : WordProblem.Word k) (hu : WordProblem.IsTrivial R u) :
    FreeGroup.mk (subst u) ∈ Subgroup.normalClosure (RJset R) := by
  rw [mk_subst]
  have hle : Subgroup.normalClosure (WordProblem.relSet R) ≤
      (Subgroup.normalClosure (RJset R)).comap (iota k) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, hr, rfl⟩
    show iota k (FreeGroup.mk r) ∈ Subgroup.normalClosure (RJset R)
    rw [← mk_subst]
    exact Subgroup.subset_normalClosure ⟨subst r, List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
  exact hle hu

/-- **Lemma 8.4 (f) ⟹**: `u = 1` in `G` ⇒ `[x, ι(u)] ∈ N`. -/
theorem N_of_trivial (u : WordProblem.Word k) (hu : WordProblem.IsTrivial R u) :
    FreeGroup.mk (commA (xw k) (subst u)) ∈ NsubJ (TL R) := by
  have hc := nc_RJ_central R (iota_mem_nc R u hu)
  rw [Subgroup.mem_center_iff] at hc
  rw [← QuotientGroup.eq_one_iff, mk_commA]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [mul_assoc (QuotientGroup.mk (FreeGroup.mk (xw k)) : EQ R), ← hc]
  group

/-! ### The permutation representation on `G × ℤ^Ω` -/

section Perm

variable {H Ω : Type*} [Group H]

/-- Left multiplication by `(h, e)` on `H × (Ω → ℤ)`. -/
def lperm (h : H) (e : Ω → ℤ) : Equiv.Perm (H × (Ω → ℤ)) where
  toFun y := (h * y.1, y.2 + e)
  invFun y := (h⁻¹ * y.1, y.2 - e)
  left_inv y := by simp
  right_inv y := by simp

@[simp] lemma lperm_apply (h : H) (e : Ω → ℤ) (y : H × (Ω → ℤ)) : lperm h e y = (h * y.1, y.2 + e) := rfl

lemma lperm_inv_apply (h : H) (e : Ω → ℤ) (y : H × (Ω → ℤ)) : (lperm h e)⁻¹ y = (h⁻¹ * y.1, y.2 - e) := rfl

lemma lperm_mul (h h' : H) (e e' : Ω → ℤ) : lperm h e * lperm h' e' = lperm (h * h') (e' + e) := by
  ext y <;> simp [mul_assoc, add_assoc]

variable [DecidableEq Ω]

/-- The coset reflection `y ↦ h^c y`, `c = 2κ(y₁) − 2 y₂(ω)` (with `e = e_ω`). -/
def shf (h : H) (ω : Ω) (κ : H → ℤ) (y : H × (Ω → ℤ)) : H × (Ω → ℤ) :=
  (h ^ (2 * κ y.1 - 2 * y.2 ω) * y.1, y.2 + (2 * κ y.1 - 2 * y.2 ω) • Pi.single ω 1)

variable {h : H} {ω : Ω} {κ : H → ℤ}

lemma shf_shf (hκ : ∀ (n : ℤ) g, κ (h ^ n * g) = κ g) (y : H × (Ω → ℤ)) : shf h ω κ (shf h ω κ y) = y := by
  rcases y with ⟨g, v⟩
  simp only [shf, hκ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have e : 2 * κ g - 2 * (v ω + (2 * κ g - 2 * v ω)) = -(2 * κ g - 2 * v ω) := by ring
  rw [e, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, neg_smul, add_neg_cancel_right]

/-- The reflection as a permutation. -/
def sperm (h : H) (ω : Ω) (κ : H → ℤ) (hκ : ∀ (n : ℤ) g, κ (h ^ n * g) = κ g) : Equiv.Perm (H × (Ω → ℤ)) :=
  Function.Involutive.toPerm (shf h ω κ) (shf_shf hκ)

lemma sperm_apply (hκ : ∀ (n : ℤ) g, κ (h ^ n * g) = κ g) (y : H × (Ω → ℤ)) :
    sperm h ω κ hκ y = shf h ω κ y := rfl

lemma sperm_sq (hκ : ∀ (n : ℤ) g, κ (h ^ n * g) = κ g) : sperm h ω κ hκ * sperm h ω κ hκ = 1 :=
  Equiv.ext fun y => shf_shf hκ y

/-- `s_d L_d = L_d⁻¹ s_d`. -/
lemma sperm_lperm (hκ : ∀ (n : ℤ) g, κ (h ^ n * g) = κ g) :
    sperm h ω κ hκ * lperm h (Pi.single ω 1) = (lperm h (Pi.single ω 1))⁻¹ * sperm h ω κ hκ := by
  ext ⟨g, v⟩ : 1
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, lperm_apply, lperm_inv_apply, sperm_apply, sperm_apply]
  have hk1 : κ (h * g) = κ g := by simpa using hκ 1 g
  simp only [shf, hk1, Pi.add_apply, Pi.single_eq_same]
  rw [show 2 * κ g - 2 * (v ω + 1) = (2 * κ g - 2 * v ω) - 2 by ring]
  refine Prod.ext ?_ ?_
  · simp only
    group
  · simp only
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma slperm_sq (hκ : ∀ (n : ℤ) g, κ (h ^ n * g) = κ g) :
    (sperm h ω κ hκ * lperm h (Pi.single ω 1)) * (sperm h ω κ hκ * lperm h (Pi.single ω 1)) = 1 := by
  have key := sperm_lperm (ω := ω) hκ
  calc (sperm h ω κ hκ * lperm h (Pi.single ω 1)) * (sperm h ω κ hκ * lperm h (Pi.single ω 1))
      = (sperm h ω κ hκ * lperm h (Pi.single ω 1)) * sperm h ω κ hκ * lperm h (Pi.single ω 1) := by
        rw [← mul_assoc]
    _ = (lperm h (Pi.single ω 1))⁻¹ * (sperm h ω κ hκ * sperm h ω κ hκ) * lperm h (Pi.single ω 1) := by
        rw [key]; simp only [mul_assoc]
    _ = 1 := by rw [sperm_sq hκ, mul_one, inv_mul_cancel]

end Perm

/-- The group `G = ⟨a | R⟩`. -/
abbrev GP := FreeGroup (Fin k) ⧸ Subgroup.normalClosure (WordProblem.relSet R)

/-- The set `B₀ = G × ℤ^Ω` (`Ω = Fin (k+2)`). -/
abbrev YP := GP R × (Fin (k + 2) → ℤ)

/-- The `G`-component of `d`. -/
def dg : DI k → GP R
  | Sum.inl _ => 1
  | Sum.inr i => QuotientGroup.mk (FreeGroup.of i)

/-- The `Ω`-coordinate of `d`. -/
def dom : DI k → Fin (k + 2)
  | Sum.inl ω => ω
  | Sum.inr i => i.addNat 2

open Classical in
/-- The coset twist: `κ(g) = [g ≠ 1]` for `d_{0'}`, else `0`. -/
noncomputable def kap : DI k → GP R → ℤ
  | Sum.inl ω => fun g => if ω = 1 ∧ g ≠ 1 then 1 else 0
  | Sum.inr _ => fun _ => 0

lemma kap_inv (d : DI k) (n : ℤ) (g : GP R) : kap R d (dg R d ^ n * g) = kap R d g := by
  rcases d with ω | i
  · simp [dg]
  · rfl

/-- `L_d`. -/
def Ld (d : DI k) : Equiv.Perm (YP R) := lperm (dg R d) (Pi.single (dom d) 1)

/-- `s_d`. -/
noncomputable def Sd (d : DI k) : Equiv.Perm (YP R) := sperm (dg R d) (dom d) (kap R d) (kap_inv R d)

/-- The letter permutations: `σ_d ↦ s_d`, `σ'_d ↦ s_d L_d`. -/
noncomputable def rq : Ltr k → Equiv.Perm (YP R)
  | (d, false) => Sd R d
  | (d, true) => Sd R d * Ld R d

lemma rq_sq (q : Ltr k) : rq R q * rq R q = 1 := by
  rcases q with ⟨d, b⟩
  cases b
  · exact sperm_sq (kap_inv R d)
  · exact slperm_sq (kap_inv R d)

/-- The representation `ρ : F → Perm(G × ℤ^Ω)`. -/
noncomputable def rho : FreeGroup (Ltr k) →* Equiv.Perm (YP R) := FreeGroup.lift (rq R)

lemma rho_of_inv (q : Ltr k) : rho R (FreeGroup.of q)⁻¹ = rho R (FreeGroup.of q) := by
  rw [map_inv, rho, FreeGroup.lift_apply_of]
  exact inv_eq_of_mul_eq_one_right (rq_sq R q)

lemma rho_theta (g : FreeGroup (Ltr k)) : rho R (thetaA g) = rho R g := by
  have : (rho R).comp thetaA = rho R := FreeGroup.ext_hom _ _ fun q => by
    simp only [MonoidHom.comp_apply, thetaA_of]
    exact rho_of_inv R q
  exact DFunLike.congr_fun this g

lemma rho_dw (d : DI k) : rho R (FreeGroup.mk (dw d)) = Ld R d := by
  rw [dw, mk_cons, map_mul, show FreeGroup.mk [((d, false), true)] = FreeGroup.of (d, false) from rfl,
    show FreeGroup.mk [((d, true), true)] = FreeGroup.of (d, true) from rfl, rho, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]
  show Sd R d * (Sd R d * Ld R d) = Ld R d
  rw [← mul_assoc, Sd, sperm_sq, one_mul]

/-- `G` acting on the first factor. -/
def gperm : GP R →* Equiv.Perm (YP R) where
  toFun g := lperm g 0
  map_one' := by ext y <;> simp
  map_mul' g g' := by rw [lperm_mul, add_zero]

lemma rho_alw (i : Fin k) : rho R (FreeGroup.mk (alw i)) = gperm R (QuotientGroup.mk (FreeGroup.of i)) := by
  rw [alw, mk_append, mk_invA, map_mul, map_inv, rho_dw, rho_dw]
  ext ⟨g, v⟩ : 1
  rw [Equiv.Perm.mul_apply]
  simp only [Ld]
  rw [lperm_inv_apply]
  simp [gperm, dg, dom]

lemma rho_iota : (rho R).comp (iota k) = (gperm R).comp (QuotientGroup.mk' _) :=
  FreeGroup.ext_hom _ _ fun i => by
    simp only [MonoidHom.comp_apply, iota, FreeGroup.lift_apply_of, QuotientGroup.mk'_apply]
    exact rho_alw R i

lemma rho_subst (u : WordProblem.Word k) :
    rho R (FreeGroup.mk (subst u)) = gperm R (QuotientGroup.mk (FreeGroup.mk u)) := by
  rw [mk_subst]
  exact DFunLike.congr_fun (rho_iota R) _

lemma Ld_comm (ω : Fin (k + 2)) (d : DI k) : Ld R (Sum.inl ω) * Ld R d = Ld R d * Ld R (Sum.inl ω) := by
  simp only [Ld, lperm_mul, dg, one_mul, mul_one, add_comm]

lemma rho_RJ {r : LW k} (hr : r ∈ RJ R) : rho R (FreeGroup.mk r) = 1 := by
  rcases List.mem_append.1 hr with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
      rw [mk_cons, map_mul, show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, rho,
        FreeGroup.lift_apply_of]
      exact rq_sq R q
    · obtain ⟨ω, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
      rw [mk_commA, map_mul, map_mul, map_mul, map_inv, map_inv, rho_dw, rho_dw, Ld_comm]
      group
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 h
    rw [rho_subst]
    have : (QuotientGroup.mk (FreeGroup.mk r') : GP R) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨r', hr', rfl⟩)
    rw [this, map_one]

lemma rho_TL_sq {t : LW k} (ht : t ∈ TL R) : rho R (FreeGroup.mk t) * rho R (FreeGroup.mk t) = 1 := by
  rcases List.mem_append.1 ht with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
      rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, rho, FreeGroup.lift_apply_of]
      exact rq_sq R q
    · rw [rho_RJ R h, one_mul]
  · obtain ⟨q, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    rw [mk_cons, map_mul, rho_RJ R hr, mul_one,
      show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, rho, FreeGroup.lift_apply_of]
    exact rq_sq R q

/-- `N ≤ ker ρ`. -/
theorem N_le_ker : NsubJ (TL R) ≤ (rho R).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g, ⟨t, ht, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, rho_theta]
  exact rho_TL_sq R ht

/-- **Lemma 8.3 / 8.4 (f) ⟸**: `[x, ι(u)] ∈ N` ⇒ `u = 1` in `G`. -/
theorem trivial_of_N (u : WordProblem.Word k)
    (h : FreeGroup.mk (commA (xw k) (subst u)) ∈ NsubJ (TL R)) : WordProblem.IsTrivial R u := by
  have h1 : rho R (FreeGroup.mk (commA (xw k) (subst u))) = 1 := N_le_ker R h
  set g : GP R := QuotientGroup.mk (FreeGroup.mk u) with hg
  show FreeGroup.mk u ∈ Subgroup.normalClosure (WordProblem.relSet R)
  rw [← QuotientGroup.eq_one_iff, ← hg]
  by_contra hne
  have hX : rho R (FreeGroup.mk (xw k)) = Sd R (Sum.inl 0) * Sd R (Sum.inl 1) := by
    rw [xw, mk_cons, map_mul, mk_single_true, mk_single_true, rho, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    rfl
  rw [mk_commA, map_mul, map_mul, map_mul, map_inv, map_inv, rho_subst, hX, ← hg] at h1
  set S0 := Sd R (Sum.inl 0)
  set S1 := Sd R (Sum.inl (1 : Fin (k + 2)))
  have hS0 : S0 * S0 = 1 := sperm_sq (kap_inv R _)
  have hS1 : S1 * S1 = 1 := sperm_sq (kap_inv R _)
  have key : gperm R g * (S1 * S0) * (gperm R g)⁻¹ = S1 * S0 := by
    have hinv : (S0 * S1)⁻¹ = S1 * S0 := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hS0, inv_eq_of_mul_eq_one_right hS1]
    rw [← hinv]
    have : (S0 * S1) * (gperm R g * (S0 * S1)⁻¹ * (gperm R g)⁻¹) = 1 := by rw [← h1]; group
    rw [eq_inv_of_mul_eq_one_right this]
  have e := congrArg (fun σ : Equiv.Perm (YP R) => σ ((1 : GP R), (0 : Fin (k + 2) → ℤ))) key
  have hginv : g⁻¹ ≠ 1 := inv_ne_one.2 hne
  simp only [Equiv.Perm.mul_apply, gperm, MonoidHom.coe_mk, OneHom.coe_mk, lperm_inv_apply, lperm_apply,
    S0, S1, Sd, sperm_apply, shf, kap, dg, dom] at e
  simp [hginv] at e
  have := congrFun e 1
  simp at this

end IceComp
