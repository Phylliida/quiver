import QuiverMutation.WordProblem.Defs
import QuiverMutation.WordProblem.AanderaaCohen

/-!
# A finite presentation of the Aanderaa–Cohen group

Milestone N7 of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.10.

Let `n := mm.quads.length`. Generators `Fin (n + 4)`: `gT = 0`, `gX = 1`, `gY = 2`, `gR j = 3 + j`,
`gK = n + 3`. Relators (`presRels mm`, computable in `mm`):
1. `[x, y]`;
2. for each quadruple `j`, three relators `r_j W r_j⁻¹ W′⁻¹` saying `r_j θsrc(g) r_j⁻¹ = θtgt(g)` for
   `g = t, x, y` (the generators of `G`);
3. `[k, t]` and `[k, r_j]` for each `j`.

We show `PresentedGroup (relSet (presRels mm)) ≅ AC mm` on generators (`ψ` with left inverse `χ`), so
`IsTrivial (presRels mm) w ↔ evalW (gensAC mm) w = 1`, and with `ac_main`:
`IsTrivial (presRels mm) (commWord n α β) ↔ (α, β) ∈ mm.Halting`.
-/

namespace WordProblem

/-! ### Two group identities -/

theorem conj_rel_iff {Q : Type*} [Group Q] (x a b : Q) :
    x * a * x⁻¹ * b⁻¹ = 1 ↔ x * a = b * x := by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

/-! ### Words evaluated through a hom out of `G` -/

section EvalHom

variable {Q : Type*} [Group Q] {n : ℕ} (g : Fin (n + 4) → Q) (f : G →* Q)
  (hT : f T0 = g gT) (hX : f X = g gX) (hY : f Y = g gY)
include hT hX hY

theorem evalW_tWord_hom (a b : ℕ) : evalW g (tWord n a b) = f (tt a b) := by
  rw [evalW_tWord, tt_eq]
  simp only [map_mul, map_zpow, hT, hX, hY]

omit hT hY in
theorem evalW_repX (m : ℕ) : evalW g (List.replicate m (gX, true)) = f (X ^ (m : ℤ)) := by
  rw [evalW_replicate_true, map_zpow, hX, zpow_natCast]

omit hT hX in
theorem evalW_repY (m : ℕ) : evalW g (List.replicate m (gY, true)) = f (Y ^ (m : ℤ)) := by
  rw [evalW_replicate_true, map_zpow, hY, zpow_natCast]

end EvalHom

/-! ### The relators -/

/-- The relator `[x, y] = x y x⁻¹ y⁻¹`. -/
def xyComm {n : ℕ} : Word (n + 4) := [(gX, true), (gY, true), (gX, false), (gY, false)]

theorem evalW_xyComm {Q : Type*} [Group Q] {n : ℕ} (g : Fin (n + 4) → Q) :
    evalW g xyComm = g gX * g gY * (g gX)⁻¹ * (g gY)⁻¹ := by
  simp [xyComm, mul_assoc]

section Words

variable (mm : ModMachine)

/-- Word for `θsrc q T0 = t(a, b)`. -/
def srcT (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (mm.quads.length + 4) :=
  tWord mm.quads.length q.1 q.2.1

/-- Word for `θtgt q T0`: `t(c, 0)` (R) or `t(0, c)` (L). -/
def tgtT (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (mm.quads.length + 4) :=
  match q.2.2.2 with
  | .right => tWord mm.quads.length q.2.2.1 0
  | .left => tWord mm.quads.length 0 q.2.2.1

/-- Word for `θsrc q X = x^M`. -/
def srcX : Word (mm.quads.length + 4) := List.replicate mm.M (gX, true)

/-- Word for `θtgt q X`: `x^{M²}` (R) or `x` (L). -/
def tgtX (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (mm.quads.length + 4) :=
  match q.2.2.2 with
  | .right => List.replicate (mm.M ^ 2) (gX, true)
  | .left => [(gX, true)]

/-- Word for `θsrc q Y = y^M`. -/
def srcY : Word (mm.quads.length + 4) := List.replicate mm.M (gY, true)

/-- Word for `θtgt q Y`: `y` (R) or `y^{M²}` (L). -/
def tgtY (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (mm.quads.length + 4) :=
  match q.2.2.2 with
  | .right => [(gY, true)]
  | .left => List.replicate (mm.M ^ 2) (gY, true)

/-- The three relators of quadruple `j`: `r_j θsrc(g) r_j⁻¹ = θtgt(g)` for `g = t, x, y`. -/
def quadRels (j : Fin mm.quads.length) : List (Word (mm.quads.length + 4)) :=
  [conjW (gR j) (srcT mm (mm.quads[j.1]'j.2)) (tgtT mm (mm.quads[j.1]'j.2)),
   conjW (gR j) (srcX mm) (tgtX mm (mm.quads[j.1]'j.2)),
   conjW (gR j) (srcY mm) (tgtY mm (mm.quads[j.1]'j.2))]

/-- The finite relator list: `[x,y]`, the quadruple relators, `[k,t]` and the `[k, r_j]`. -/
def presRels : List (Word (mm.quads.length + 4)) :=
  xyComm :: ((List.finRange mm.quads.length).flatMap (quadRels mm) ++
    (kComm gT :: (List.finRange mm.quads.length).map fun j => kComm (gR j)))

theorem xyComm_mem : xyComm ∈ presRels mm := List.mem_cons_self

theorem quadRels_mem (j : Fin mm.quads.length) {r : Word (mm.quads.length + 4)}
    (hr : r ∈ quadRels mm j) : r ∈ presRels mm :=
  List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hr⟩))

theorem kComm_gT_mem : kComm gT ∈ presRels mm :=
  List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

theorem kComm_gR_mem (j : Fin mm.quads.length) : kComm (gR j) ∈ presRels mm :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)))

theorem mem_presRels_cases {r : Word (mm.quads.length + 4)} (hr : r ∈ presRels mm) :
    r = xyComm ∨ (∃ j, r ∈ quadRels mm j) ∨ r = kComm gT ∨ ∃ j, r = kComm (gR j) := by
  simp only [presRels, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_map] at hr
  rcases hr with h | (⟨j, hj⟩ | h | ⟨j, hj⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, hj⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj.symm⟩))

/-! ### Evaluation of the quadruple words through a hom out of `G` -/

section EvalQuad

variable {Q : Type*} [Group Q] (g : Fin (mm.quads.length + 4) → Q) (f : G →* Q)
  (hT : f T0 = g gT) (hX : f X = g gX) (hY : f Y = g gY)
include hT hX hY

theorem evalW_srcT (q : ℕ × ℕ × ℕ × Turing.Dir) : evalW g (srcT mm q) = f (θsrc mm q T0) := by
  rw [srcT, evalW_tWord_hom g f hT hX hY]
  show _ = f (θ mm.M mm.M q.1 q.2.1 T0)
  rw [θ_T0]

theorem evalW_tgtT (q : ℕ × ℕ × ℕ × Turing.Dir) : evalW g (tgtT mm q) = f (θtgt mm q T0) := by
  obtain ⟨a, b, c, D⟩ := q
  cases D
  · show evalW g (tWord mm.quads.length 0 c) = f (θ 1 ((mm.M : ℤ) ^ 2) 0 c T0)
    rw [evalW_tWord_hom g f hT hX hY, θ_T0, Nat.cast_zero]
  · show evalW g (tWord mm.quads.length c 0) = f (θ ((mm.M : ℤ) ^ 2) 1 c 0 T0)
    rw [evalW_tWord_hom g f hT hX hY, θ_T0, Nat.cast_zero]

omit hT hY in
theorem evalW_srcX (q : ℕ × ℕ × ℕ × Turing.Dir) : evalW g (srcX mm) = f (θsrc mm q X) := by
  rw [srcX, evalW_repX g f hX]
  show _ = f (θ mm.M mm.M q.1 q.2.1 X)
  rw [θ_X]

omit hT hY in
theorem evalW_tgtX (q : ℕ × ℕ × ℕ × Turing.Dir) : evalW g (tgtX mm q) = f (θtgt mm q X) := by
  obtain ⟨a, b, c, D⟩ := q
  cases D
  · show evalW g [(gX, true)] = f (θ 1 ((mm.M : ℤ) ^ 2) 0 c X)
    rw [θ_X, zpow_one, hX]
    simp
  · show evalW g (List.replicate (mm.M ^ 2) (gX, true)) = f (θ ((mm.M : ℤ) ^ 2) 1 c 0 X)
    rw [evalW_repX g f hX, θ_X, Nat.cast_pow]

omit hT hX in
theorem evalW_srcY (q : ℕ × ℕ × ℕ × Turing.Dir) : evalW g (srcY mm) = f (θsrc mm q Y) := by
  rw [srcY, evalW_repY g f hY]
  show _ = f (θ mm.M mm.M q.1 q.2.1 Y)
  rw [θ_Y]

omit hT hX in
theorem evalW_tgtY (q : ℕ × ℕ × ℕ × Turing.Dir) : evalW g (tgtY mm q) = f (θtgt mm q Y) := by
  obtain ⟨a, b, c, D⟩ := q
  cases D
  · show evalW g (List.replicate (mm.M ^ 2) (gY, true)) = f (θ 1 ((mm.M : ℤ) ^ 2) 0 c Y)
    rw [evalW_repY g f hY, θ_Y, Nat.cast_pow]
  · show evalW g [(gY, true)] = f (θ ((mm.M : ℤ) ^ 2) 1 c 0 Y)
    rw [θ_Y, zpow_one, hY]
    simp

/-- Every quadruple relator evaluates to `r_j · f(θsrc g₀) · r_j⁻¹ · f(θtgt g₀)⁻¹` for some `g₀`. -/
theorem evalW_quadRels (j : Fin mm.quads.length) {r : Word (mm.quads.length + 4)}
    (hr : r ∈ quadRels mm j) :
    ∃ g₀ : G, evalW g r = g (gR j) * f (θsrc mm (mm.quads[j.1]'j.2) g₀) * (g (gR j))⁻¹ *
      (f (θtgt mm (mm.quads[j.1]'j.2) g₀))⁻¹ := by
  simp only [quadRels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨T0, by rw [evalW_conjW, evalW_srcT mm g f hT hX hY, evalW_tgtT mm g f hT hX hY]⟩
  · exact ⟨X, by rw [evalW_conjW, evalW_srcX mm g f hX _, evalW_tgtX mm g f hX]⟩
  · exact ⟨Y, by rw [evalW_conjW, evalW_srcY mm g f hY _, evalW_tgtY mm g f hY]⟩

end EvalQuad

end Words

/-! ### The generators in `AC mm` and the hom `ψ` -/

section Psi

variable (mm : ModMachine)

/-- `G → AC mm`. -/
noncomputable def embAC : G →* AC mm := HNNExtension.of.comp (acTower mm).emb

/-- The images of the generators in `AC mm`: `t, x, y ↦ emb T0, emb X, emb Y`, `r_j ↦ L_j`,
`k ↦` the stable letter of `AC mm`. -/
noncomputable def gensAC : Fin (mm.quads.length + 4) → AC mm :=
  genFun (embAC mm T0) (embAC mm X) (embAC mm Y)
    (fun j => HNNExtension.of ((acTower mm).letter j)) HNNExtension.t

theorem embAC_letter_rel (j : ℕ) (hj : j < mm.quads.length) (g : G) :
    (HNNExtension.of ((acTower mm).letter j) : AC mm) * embAC mm (θsrc mm mm.quads[j] g) =
      embAC mm (θtgt mm mm.quads[j] g) * HNNExtension.of ((acTower mm).letter j) := by
  simp only [embAC, MonoidHom.comp_apply, ← map_mul, acTower_letter_rel mm j hj g]

theorem t_commute_of_mem {a : (acTower mm).P} (ha : a ∈ tGen mm) :
    (HNNExtension.t : AC mm) * HNNExtension.of a = HNNExtension.of a * HNNExtension.t :=
  (t_comm_iff (tGen mm) a).2 ha

/-- All relators hold in `AC mm`. -/
theorem relators_hold : ∀ r ∈ presRels mm, evalW (gensAC mm) r = 1 := by
  intro r hr
  have hT : embAC mm T0 = gensAC mm gT := by simp [gensAC]
  have hX : embAC mm X = gensAC mm gX := by simp [gensAC]
  have hY : embAC mm Y = gensAC mm gY := by simp [gensAC]
  rcases mem_presRels_cases mm hr with rfl | ⟨j, hj⟩ | rfl | ⟨j, rfl⟩
  · rw [evalW_xyComm, ← hX, ← hY, conj_rel_iff, ← map_mul, ← map_mul, commute_XY.eq]
  · obtain ⟨g₀, hg₀⟩ := evalW_quadRels mm (gensAC mm) (embAC mm) hT hX hY j hj
    rw [hg₀, conj_rel_iff]
    simp only [gensAC, genFun_gR]
    exact embAC_letter_rel mm j.1 j.2 g₀
  · rw [evalW_kComm, conj_rel_iff]
    simp only [gensAC, genFun_gK, genFun_gT, embAC, MonoidHom.comp_apply]
    exact t_commute_of_mem mm (Subgroup.subset_closure (Or.inl rfl))
  · rw [evalW_kComm, conj_rel_iff]
    simp only [gensAC, genFun_gK, genFun_gR]
    exact t_commute_of_mem mm (acTower_letter_mem_tGen mm j.1 j.2)

/-- The presented group. -/
abbrev Pr := PresentedGroup (relSet (presRels mm))

/-- `ψ : Pr → AC mm`, generators to `gensAC`. -/
noncomputable def ψ : Pr mm →* AC mm :=
  PresentedGroup.toGroup (f := gensAC mm) (by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := hr
    rw [lift_mk_eq_evalW]
    exact relators_hold mm w hw)

theorem ψ_of (i : Fin (mm.quads.length + 4)) : ψ mm (PresentedGroup.of i) = gensAC mm i :=
  PresentedGroup.toGroup.of _

theorem ψ_mk (w : Word (mm.quads.length + 4)) :
    ψ mm (PresentedGroup.mk _ (FreeGroup.mk w)) = evalW (gensAC mm) w := by
  rw [← lift_mk_eq_evalW]
  have e : (ψ mm).comp (PresentedGroup.mk _) = FreeGroup.lift (gensAC mm) := by
    apply FreeGroup.ext_hom; intro i
    rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
    exact ψ_of mm i
  exact DFunLike.congr_fun e (FreeGroup.mk w)

end Psi

/-! ### The inverse hom `χ` -/

section Chi

variable (mm : ModMachine)

theorem mk_eq_lift_of {k : ℕ} (rels : Set (FreeGroup (Fin k))) :
    PresentedGroup.mk rels = FreeGroup.lift PresentedGroup.of := by
  apply FreeGroup.ext_hom; intro x
  rw [FreeGroup.lift_apply_of]
  rfl

/-- Generators of `Pr mm`. -/
abbrev pg (i : Fin (mm.quads.length + 4)) : Pr mm := PresentedGroup.of i

/-- Every relator evaluates to `1` in `Pr mm`. -/
theorem evalW_pg_eq_one {r : Word (mm.quads.length + 4)} (hr : r ∈ presRels mm) :
    evalW (pg mm) r = 1 := by
  have h := mk_relator_eq_one hr
  rw [mk_eq_lift_of, lift_mk_eq_evalW] at h
  exact h

theorem commute_pgX_pgY : Commute (pg mm gX) (pg mm gY) := by
  have h := evalW_pg_eq_one mm (xyComm_mem mm)
  rw [evalW_xyComm, conj_rel_iff] at h
  exact h

/-- `G → Pr mm`: `t, x, y ↦ pg gT, pg gX, pg gY`. -/
noncomputable def fG : G →* Pr mm := liftG (pg mm gT) (pg mm gX) (pg mm gY) (commute_pgX_pgY mm)

theorem fG_T0 : fG mm T0 = pg mm gT := liftG_T0 _ _ _ _
theorem fG_X : fG mm X = pg mm gX := liftG_X _ _ _ _
theorem fG_Y : fG mm Y = pg mm gY := liftG_Y _ _ _ _

/-- Images of the tower letters in `Pr mm`. -/
noncomputable def ysPr (i : ℕ) : Pr mm :=
  if h : i < mm.quads.length then pg mm (gR ⟨i, h⟩) else 1

theorem ysPr_rel (j : ℕ) (hj : j < mm.quads.length) (g : G) :
    ysPr mm j * fG mm (θsrc mm mm.quads[j] g) = fG mm (θtgt mm mm.quads[j] g) * ysPr mm j := by
  rw [ysPr, dif_pos hj]
  set r := pg mm (gR ⟨j, hj⟩)
  -- both sides of `r * fG (θsrc g) * r⁻¹ = fG (θtgt g)` are homs in `g`
  have key : ((MulAut.conj r).toMonoidHom.comp ((fG mm).comp (θsrc mm mm.quads[j]))) =
      (fG mm).comp (θtgt mm mm.quads[j]) := by
    have hrel : ∀ r' ∈ quadRels mm ⟨j, hj⟩, evalW (pg mm) r' = 1 :=
      fun r' hr' => evalW_pg_eq_one mm (quadRels_mem mm _ hr')
    have hT := (fG_T0 mm).symm
    have hX := (fG_X mm).symm
    have hY := (fG_Y mm).symm
    have e1 := hrel _ (List.mem_cons_self)
    have e2 := hrel _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have e3 := hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [evalW_conjW, evalW_srcT mm _ _ hT.symm hX.symm hY.symm,
      evalW_tgtT mm _ _ hT.symm hX.symm hY.symm, mul_inv_eq_one] at e1
    rw [evalW_conjW, evalW_srcX mm _ _ hX.symm (mm.quads[j]),
      evalW_tgtX mm _ _ hX.symm, mul_inv_eq_one] at e2
    rw [evalW_conjW, evalW_srcY mm _ _ hY.symm (mm.quads[j]),
      evalW_tgtY mm _ _ hY.symm, mul_inv_eq_one] at e3
    apply hom_ext_G
    · simpa [MulAut.conj_apply] using e1
    · simpa [MulAut.conj_apply] using e2
    · simpa [MulAut.conj_apply] using e3
  have hg := DFunLike.congr_fun key g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hg
  exact (mul_inv_eq_iff_eq_mul.1 hg)

/-- `acTower mm → Pr mm`. -/
noncomputable def χP : (acTower mm).P →* Pr mm :=
  towerLift (mm.quads.map (acDatum mm)) (fG mm) (ysPr mm)
    (acTower_hys mm (fG mm) (ysPr mm) (ysPr_rel mm))

theorem χP_emb (g : G) : χP mm ((acTower mm).emb g) = fG mm g :=
  towerLift_emb _ _ _ _ g

theorem χP_letter (j : ℕ) (hj : j < mm.quads.length) :
    χP mm ((acTower mm).letter j) = pg mm (gR ⟨j, hj⟩) := by
  have h := towerLift_letter (mm.quads.map (acDatum mm)) (fG mm) (ysPr mm)
    (acTower_hys mm (fG mm) (ysPr mm) (ysPr_rel mm)) j (by simpa using hj)
  rw [ysPr, dif_pos hj] at h
  exact h

theorem tGen_le_centralizer :
    tGen mm ≤ (Subgroup.centralizer {pg mm gK}).comap (χP mm) := by
  rw [tGen, Subgroup.closure_le]
  rintro x (hx | hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, Subgroup.mem_comap, χP_emb, fG_T0, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    have h := evalW_pg_eq_one mm (kComm_gT_mem mm)
    rw [evalW_kComm, conj_rel_iff] at h
    exact h
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < mm.quads.length := by
      have := hi
      rwa [acTower, tower_letters_length, List.length_map] at this
    have e : (acTower mm).letters[i] = (acTower mm).letter i := by
      rw [Tower.letter, List.getD_eq_getElem]
    rw [SetLike.mem_coe, Subgroup.mem_comap, e, χP_letter mm i hi',
      Subgroup.mem_centralizer_iff]
    rintro _ rfl
    have h := evalW_pg_eq_one mm (kComm_gR_mem mm ⟨i, hi'⟩)
    rw [evalW_kComm, conj_rel_iff] at h
    exact h

/-- `χ : AC mm → Pr mm`. -/
noncomputable def χ : AC mm →* Pr mm :=
  HNNExtension.lift (χP mm) (pg mm gK) (by
    intro a
    have h := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 (tGen_le_centralizer mm a.2))
      (pg mm gK) rfl
    exact h)

theorem χ_comp_ψ : (χ mm).comp (ψ mm) = MonoidHom.id (Pr mm) := by
  apply PresentedGroup.ext
  intro i
  rw [MonoidHom.comp_apply, ψ_of, MonoidHom.id_apply]
  rcases gen_cases i with rfl | rfl | rfl | ⟨j, rfl⟩ | rfl
  · simp only [gensAC, genFun_gT, embAC, MonoidHom.comp_apply, χ, HNNExtension.lift_of]
    rw [χP_emb, fG_T0]
  · simp only [gensAC, genFun_gX, embAC, MonoidHom.comp_apply, χ, HNNExtension.lift_of]
    rw [χP_emb, fG_X]
  · simp only [gensAC, genFun_gY, embAC, MonoidHom.comp_apply, χ, HNNExtension.lift_of]
    rw [χP_emb, fG_Y]
  · simp only [gensAC, genFun_gR, χ, HNNExtension.lift_of]
    rw [χP_letter mm j.1 j.2]
  · simp only [gensAC, genFun_gK, χ, HNNExtension.lift_t]

theorem ψ_injective : Function.Injective (ψ mm) := by
  apply Function.LeftInverse.injective (g := χ mm)
  intro x
  exact DFunLike.congr_fun (χ_comp_ψ mm) x

end Chi

/-! ### Triviality -/

theorem isTrivial_iff_evalW (mm : ModMachine) (w : Word (mm.quads.length + 4)) :
    IsTrivial (presRels mm) w ↔ evalW (gensAC mm) w = 1 := by
  rw [isTrivial_iff_mk, ← ψ_mk, map_eq_one_iff _ (ψ_injective mm)]

/-- **Main theorem of N7.** -/
theorem isTrivial_commWord (mm : ModMachine) (α β : ℕ) :
    IsTrivial (presRels mm) (commWord mm.quads.length α β) ↔ ((α : ℤ), (β : ℤ)) ∈ mm.Halting := by
  have hT : embAC mm T0 = gensAC mm gT := by simp [gensAC]
  have hX : embAC mm X = gensAC mm gX := by simp [gensAC]
  have hY : embAC mm Y = gensAC mm gY := by simp [gensAC]
  rw [isTrivial_iff_evalW, evalW_commWord, evalW_tWord_hom _ _ hT hX hY, conj_rel_iff]
  simp only [gensAC, genFun_gK, embAC, MonoidHom.comp_apply]
  exact ac_main mm α β

end WordProblem
