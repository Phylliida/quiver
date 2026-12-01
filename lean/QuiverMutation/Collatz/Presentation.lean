import QuiverMutation.Collatz.Group
import QuiverMutation.WordProblem.Defs
import QuiverMutation.WordProblem.TwoGen

/-!
# The explicit five-generator, seven-relator presentation of the Collatz group

Milestone C3 of the Collatz formalization (`docs/collatz/journal.md`); the analogue of
`WordProblem/Presentation.lean`.

Generators `Fin 5`: `a = 0`, `b = 1`, `t = 2`, `s = 3`, `c = 4`. Relators (`collatzRels`, explicit in
`collatzRels_eq`):
1. `t⁻¹ a² t a⁻¹`              (`t⁻¹ a² t = a`)
2. `t⁻¹ b t b⁻¹`               (`t⁻¹ b t = b`)
3. `s⁻¹ a² s a⁻⁶`              (`s⁻¹ a² s = a⁶`)
4. `s⁻¹ a b a⁻¹ s a⁴ b⁻¹ a⁻⁴`  (`s⁻¹ (a b a⁻¹) s = a⁴ b a⁻⁴`)
5. `c t c⁻¹ t⁻¹`, 6. `c s c⁻¹ s⁻¹`, 7. `c a b a⁻¹ c⁻¹ a b⁻¹ a⁻¹`  (`[c, t] = [c, s] = [c, a b a⁻¹] = 1`).

The word `collatzWord n = c · aⁿ b a⁻ⁿ · c⁻¹ · aⁿ b⁻¹ a⁻ⁿ` is `[c, a^n b a^{-n}]`.

We show `PresentedGroup (relSet collatzRels) ↪ CG` on generators (`ψ` with left inverse `χ`), so
`IsTrivial collatzRels w ↔ evalW gensCG w = 1`, and with `collatz_ac_main`:

**`isTrivial_collatz_iff (n : ℕ) (hn : 1 ≤ n) :
  IsTrivial collatzRels (collatzWord n) ↔ ∃ k, collatz^[k] n = 1`**

(`isTrivial_collatzWord_iff'` is the same without `1 ≤ n`; both sides are false for `n = 0`). Integer form in
the presented group: `comm_bP_eq_one_iff : ⁅pc, bP n⁆ = 1 ↔ n ∈ compOne` for all `n : ℤ`.
-/

namespace Collatz

open WordProblem
open scoped commutatorElement

/-! ### Generators, words, relators -/

/-- Generator `a`. -/
def ga : Fin 5 := 0
/-- Generator `b`. -/
def gb : Fin 5 := 1
/-- Generator `t`. -/
def gt : Fin 5 := 2
/-- Generator `s`. -/
def gs : Fin 5 := 3
/-- Generator `c`. -/
def gc : Fin 5 := 4

/-- `x⁻¹ u x v⁻¹`; as a relator it says `x⁻¹ u x = v`. -/
def conjRel (x : Fin 5) (u v : Word 5) : Word 5 := (x, false) :: (u ++ ((x, true) :: invWord v))

/-- `c u c⁻¹ u⁻¹ = [c, u]`. -/
def commC (u : Word 5) : Word 5 := (gc, true) :: (u ++ ((gc, false) :: invWord u))

/-- `a^m`. -/
def aPow (m : ℕ) : Word 5 := List.replicate m (ga, true)

/-- `b_n = a^n b a^{-n}`. -/
def bnWord (n : ℕ) : Word 5 := aPow n ++ ((gb, true) :: List.replicate n (ga, false))

/-- The seven relators of the Collatz group. -/
def collatzRels : List (Word 5) :=
  [conjRel gt (aPow 2) (aPow 1),
   conjRel gt [(gb, true)] [(gb, true)],
   conjRel gs (aPow 2) (aPow 6),
   conjRel gs (bnWord 1) (bnWord 4),
   commC [(gt, true)],
   commC [(gs, true)],
   commC (bnWord 1)]

/-- The word `[c, a^n b a^{-n}]`. -/
def collatzWord (n : ℕ) : Word 5 := commC (bnWord n)

/-- The relators, written out (`(i, true)` is generator `i`, `(i, false)` its inverse). -/
theorem collatzRels_eq : collatzRels =
    [[(2, false), (0, true), (0, true), (2, true), (0, false)],
     [(2, false), (1, true), (2, true), (1, false)],
     [(3, false), (0, true), (0, true), (3, true),
      (0, false), (0, false), (0, false), (0, false), (0, false), (0, false)],
     [(3, false), (0, true), (1, true), (0, false), (3, true),
      (0, true), (0, true), (0, true), (0, true), (1, false),
      (0, false), (0, false), (0, false), (0, false)],
     [(4, true), (2, true), (4, false), (2, false)],
     [(4, true), (3, true), (4, false), (3, false)],
     [(4, true), (0, true), (1, true), (0, false), (4, false), (0, true), (1, false), (0, false)]] :=
  rfl

theorem collatzWord_eq (n : ℕ) : collatzWord n =
    (4, true) :: (List.replicate n (0, true) ++ (1, true) :: List.replicate n (0, false)) ++
      (4, false) :: (List.replicate n (0, true) ++ (1, false) :: List.replicate n (0, false)) := by
  simp [collatzWord, commC, bnWord, aPow, invWord, ga, gb, gc, List.map_replicate,
    List.reverse_replicate]

theorem collatzRels_length : collatzRels.length = 7 := rfl

/-! ### Evaluation -/

section Eval

variable {Q : Type*} [Group Q] (g : Fin 5 → Q)

theorem conjRel_eq_one_iff (x : Fin 5) (u v : Word 5) :
    evalW g (conjRel x u v) = 1 ↔ g x * evalW g v = evalW g u * g x := by
  have e : evalW g (conjRel x u v) = (g x)⁻¹ * (evalW g u * g x) * (evalW g v)⁻¹ := by
    simp [conjRel, mul_assoc]
  rw [e, mul_inv_eq_one, inv_mul_eq_iff_eq_mul, eq_comm]

theorem commC_eq_one_iff (u : Word 5) :
    evalW g (commC u) = 1 ↔ g gc * evalW g u = evalW g u * g gc := by
  have e : evalW g (commC u) = (g gc * evalW g u) * (evalW g u * g gc)⁻¹ := by
    simp [commC, mul_assoc]
  rw [e, mul_inv_eq_one]

variable (f : B →* Q) (hA : f A = g ga) (hB : f B0 = g gb)
include hA

theorem evalW_aPow_hom (m : ℕ) : evalW g (aPow m) = f (A ^ (m : ℤ)) := by
  rw [aPow, evalW_replicate_true, map_zpow, hA, zpow_natCast]

include hB in
theorem evalW_bnWord_hom (n : ℕ) : evalW g (bnWord n) = f (bb n) := by
  rw [bb_eq, bnWord, evalW_append, evalW_aPow_hom g f hA, evalW_cons, evalW_replicate_false,
    cond_true, map_mul, map_mul, zpow_neg, map_inv, hB, ← hA, ← map_pow, zpow_natCast, mul_assoc]

end Eval

/-! ### The generators in `CG` and the hom `ψ` -/

/-- `B → CG`. -/
noncomputable def embC : B →* CG := HNNExtension.of.comp collatzTower.emb

/-- The images of the generators in `CG`. -/
noncomputable def gensCG : Fin 5 → CG :=
  ![embC A, embC B0, HNNExtension.of tL, HNNExtension.of sL, HNNExtension.t]

theorem gensCG_ga : gensCG ga = embC A := rfl
theorem gensCG_gb : gensCG gb = embC B0 := rfl
theorem gensCG_gt : gensCG gt = HNNExtension.of tL := rfl
theorem gensCG_gs : gensCG gs = HNNExtension.of sL := rfl
theorem gensCG_gc : gensCG gc = HNNExtension.t := rfl

theorem ofL_rel {L : collatzTower.P} {x y : B} (h : L * collatzTower.emb x = collatzTower.emb y * L) :
    (HNNExtension.of L : CG) * embC x = embC y * HNNExtension.of L := by
  simp only [embC, MonoidHom.comp_apply, ← map_mul, h]

theorem t_comm_of_mem {x : collatzTower.P} (hx : x ∈ tGen) :
    (HNNExtension.t : CG) * HNNExtension.of x = HNNExtension.of x * HNNExtension.t :=
  (t_comm_iff tGen x).2 hx

/-- All relators hold in `CG`. -/
theorem relators_hold : ∀ r ∈ collatzRels, evalW gensCG r = 1 := by
  have hA : embC A = gensCG ga := rfl
  have hB : embC B0 = gensCG gb := rfl
  simp only [collatzRels, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conjRel_eq_one_iff, evalW_aPow_hom _ _ hA, evalW_aPow_hom _ _ hA, gensCG_gt]
    have := ofL_rel (tL_rel A)
    rw [θ_A, θ_A] at this
    simpa using this
  · rw [conjRel_eq_one_iff, gensCG_gt]
    have := ofL_rel (tL_rel B0)
    rw [θ_B0, θ_B0] at this
    simpa [← hB] using this
  · rw [conjRel_eq_one_iff, evalW_aPow_hom _ _ hA, evalW_aPow_hom _ _ hA, gensCG_gs]
    have := ofL_rel (sL_rel A)
    rw [θ_A, θ_A] at this
    simpa using this
  · rw [conjRel_eq_one_iff, evalW_bnWord_hom _ _ hA hB, evalW_bnWord_hom _ _ hA hB, gensCG_gs]
    have := ofL_rel (sL_rel B0)
    rw [θ_B0, θ_B0] at this
    simpa using this
  · rw [commC_eq_one_iff, gensCG_gc]
    simpa [gensCG_gt] using t_comm_of_mem tL_mem
  · rw [commC_eq_one_iff, gensCG_gc]
    simpa [gensCG_gs] using t_comm_of_mem sL_mem
  · rw [commC_eq_one_iff, gensCG_gc, evalW_bnWord_hom _ _ hA hB]
    simpa [embC] using t_comm_of_mem bb1_mem

/-- The presented Collatz group `G_C = ⟨a, b, t, s, c | collatzRels⟩`. -/
abbrev CollatzGroup := PresentedGroup (relSet collatzRels)

/-- `ψ : G_C → CG`, generators to `gensCG`. -/
noncomputable def ψ : CollatzGroup →* CG :=
  PresentedGroup.toGroup (f := gensCG) (by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := hr
    rw [lift_mk_eq_evalW]
    exact relators_hold w hw)

theorem ψ_of (i : Fin 5) : ψ (PresentedGroup.of i) = gensCG i := PresentedGroup.toGroup.of _

theorem ψ_mk (w : Word 5) : ψ (PresentedGroup.mk _ (FreeGroup.mk w)) = evalW gensCG w :=
  toGroup_mk _ w

/-! ### The inverse hom `χ` -/

/-- Generators of `G_C`. -/
abbrev pg (i : Fin 5) : CollatzGroup := PresentedGroup.of i

/-- Every relator evaluates to `1` in `G_C`. -/
theorem evalW_pg_eq_one : ∀ r ∈ collatzRels, evalW pg r = 1 := by
  intro r hr
  rw [evalW_of]
  exact mk_relator_eq_one hr

/-- `B → G_C`: `A, B0 ↦ a, b`. -/
noncomputable def fB : B →* CollatzGroup := liftB (pg ga) (pg gb)

theorem fB_A : fB A = pg ga := liftB_A _ _
theorem fB_B0 : fB B0 = pg gb := liftB_B0 _ _

/-- The relation of a datum, checked on the generators `A`, `B0`. -/
theorem datum_hys {Q : Type*} [Group Q] (f : B →* Q) (y : Q) {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0)
    (h₂ : M₂ ≠ 0) (hA : y * f (θ M₁ c₁ A) = f (θ M₂ c₂ A) * y)
    (hB : y * f (θ M₁ c₁ B0) = f (θ M₂ c₂ B0) * y) :
    ∀ h : (datum M₁ c₁ M₂ c₂ h₁ h₂).H, y * f h = f ((datum M₁ c₁ M₂ c₂ h₁ h₂).φ h) * y := by
  rintro ⟨_, g, rfl⟩
  rw [datum_φ]
  have key : (MulAut.conj y).toMonoidHom.comp (f.comp (θ M₁ c₁)) = f.comp (θ M₂ c₂) := by
    apply hom_ext_B
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [mul_inv_eq_iff_eq_mul]
      exact hA
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [mul_inv_eq_iff_eq_mul]
      exact hB
  have hg := DFunLike.congr_fun key g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hg
  exact mul_inv_eq_iff_eq_mul.1 hg

/-- Images of the tower letters in `G_C`. -/
def ysP (i : ℕ) : CollatzGroup := if i = 0 then pg gt else pg gs

/-- The seven relations in `G_C`, in usable form. -/
theorem pg_rels :
    pg gt * fB (A ^ (1 : ℤ)) = fB (A ^ (2 : ℤ)) * pg gt ∧
    pg gt * fB B0 = fB B0 * pg gt ∧
    pg gs * fB (A ^ (6 : ℤ)) = fB (A ^ (2 : ℤ)) * pg gs ∧
    pg gs * fB (bb 4) = fB (bb 1) * pg gs ∧
    pg gc * pg gt = pg gt * pg gc ∧
    pg gc * pg gs = pg gs * pg gc ∧
    pg gc * fB (bb 1) = fB (bb 1) * pg gc := by
  have h := evalW_pg_eq_one
  simp only [collatzRels, List.forall_mem_cons] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hA : fB A = pg ga := fB_A
  have hB : fB B0 = pg gb := fB_B0
  rw [conjRel_eq_one_iff, evalW_aPow_hom _ _ hA, evalW_aPow_hom _ _ hA] at h1 h3
  rw [conjRel_eq_one_iff] at h2
  rw [conjRel_eq_one_iff, evalW_bnWord_hom _ _ hA hB, evalW_bnWord_hom _ _ hA hB] at h4
  rw [commC_eq_one_iff] at h5 h6
  rw [commC_eq_one_iff, evalW_bnWord_hom _ _ hA hB] at h7
  refine ⟨by simpa using h1, by simpa [hB] using h2, by simpa using h3, by simpa using h4,
    by simpa using h5, by simpa using h6, by simpa using h7⟩

theorem ysP_hys : ∀ i (hi : i < collatzData.length) (h : (collatzData[i]).H),
    ysP i * fB h = fB ((collatzData[i]).φ h) * ysP i := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := pg_rels
  intro i hi h
  rcases i with _ | _ | i
  · refine datum_hys fB (ysP 0) one_ne_zero two_ne_zero ?_ ?_ h
    · rw [θ_A, θ_A]; exact h1
    · rw [θ_B0, θ_B0]; exact h2
  · refine datum_hys fB (ysP 1) (by norm_num) two_ne_zero ?_ ?_ h
    · rw [θ_A, θ_A]; exact h3
    · rw [θ_B0, θ_B0]; exact h4
  · exact absurd hi (by simp [collatzData])

/-- `collatzTower → G_C`. -/
noncomputable def χP : collatzTower.P →* CollatzGroup := towerLift collatzData fB ysP ysP_hys

theorem χP_emb (g : B) : χP (collatzTower.emb g) = fB g := towerLift_emb _ _ _ _ g

theorem χP_tL : χP tL = pg gt := towerLift_letter collatzData fB ysP ysP_hys 0 (by decide)

theorem χP_sL : χP sL = pg gs := towerLift_letter collatzData fB ysP ysP_hys 1 (by decide)

theorem collatzTower_letters_eq : collatzTower.letters = [tL, sL] := by
  have hl := collatzTower_letters
  match h : collatzTower.letters, hl with
  | [x, y], _ =>
    have hx : tL = x := by simp [tL, Tower.letter, h]
    have hy : sL = y := by simp [sL, Tower.letter, h]
    rw [hx, hy]

theorem tGen_le_centralizer : tGen ≤ (Subgroup.centralizer {pg gc}).comap χP := by
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := pg_rels
  rw [tGen, Subgroup.closure_le]
  rintro x (hx | hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, Subgroup.mem_comap, χP_emb, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact h7
  · have hx' : x ∈ collatzTower.letters := hx
    rw [collatzTower_letters_eq] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    rcases hx' with rfl | rfl
    · rw [χP_tL]; exact h5
    · rw [χP_sL]; exact h6

/-- `χ : CG → G_C`. -/
noncomputable def χ : CG →* CollatzGroup :=
  HNNExtension.lift χP (pg gc) (by
    intro a
    exact Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 (tGen_le_centralizer a.2)) (pg gc) rfl)

theorem χ_comp_ψ : χ.comp ψ = MonoidHom.id CollatzGroup := by
  apply PresentedGroup.ext
  intro i
  rw [MonoidHom.comp_apply, ψ_of, MonoidHom.id_apply]
  fin_cases i
  · show χ (embC A) = pg ga
    simp only [χ, embC, MonoidHom.comp_apply, HNNExtension.lift_of, χP_emb, fB_A]
  · show χ (embC B0) = pg gb
    simp only [χ, embC, MonoidHom.comp_apply, HNNExtension.lift_of, χP_emb, fB_B0]
  · show χ (HNNExtension.of tL) = pg gt
    simp only [χ, HNNExtension.lift_of, χP_tL]
  · show χ (HNNExtension.of sL) = pg gs
    simp only [χ, HNNExtension.lift_of, χP_sL]
  · show χ HNNExtension.t = pg gc
    simp only [χ, HNNExtension.lift_t]

theorem ψ_injective : Function.Injective ψ := by
  apply Function.LeftInverse.injective (g := χ)
  intro x
  exact DFunLike.congr_fun χ_comp_ψ x

/-! ### Triviality -/

theorem isTrivial_iff_evalW (w : Word 5) : IsTrivial collatzRels w ↔ evalW gensCG w = 1 := by
  rw [isTrivial_iff_mk, ← ψ_mk, map_eq_one_iff _ ψ_injective]

theorem evalW_gensCG_bnWord (n : ℕ) : evalW gensCG (bnWord n) = bG n :=
  evalW_bnWord_hom gensCG embC rfl rfl n

/-- `[c, b_n] = 1` in `G_C` iff `n ∈ A` (for `n : ℕ`). -/
theorem isTrivial_collatzWord_iff (n : ℕ) :
    IsTrivial collatzRels (collatzWord n) ↔ (n : ℤ) ∈ compOne := by
  rw [isTrivial_iff_evalW, collatzWord, commC_eq_one_iff, evalW_gensCG_bnWord, gensCG_gc]
  exact collatz_ac_main n

/-- **Collatz group theorem, presentation form** (for every `n : ℕ`). -/
theorem isTrivial_collatzWord_iff' (n : ℕ) :
    IsTrivial collatzRels (collatzWord n) ↔ ∃ k, collatz^[k] n = 1 := by
  rw [isTrivial_collatzWord_iff, natCast_mem_compOne_iff]

/-- **Collatz group theorem.** For every positive integer `n`, `[c, a^n b a^{-n}] = 1` in
`G_C = ⟨a, b, t, s, c | collatzRels⟩` iff the Collatz orbit of `n` reaches `1`. -/
theorem isTrivial_collatz_iff (n : ℕ) (_hn : 1 ≤ n) :
    IsTrivial collatzRels (collatzWord n) ↔ ∃ k, collatz^[k] n = 1 :=
  isTrivial_collatzWord_iff' n

/-- `[c, b] ≠ 1` in `G_C` (`0` is not in the component of `1`). -/
theorem not_isTrivial_collatzWord_zero : ¬ IsTrivial collatzRels (collatzWord 0) := by
  rw [isTrivial_collatzWord_iff]
  exact zero_not_mem_compOne

/-! ### Integer form inside the presented group -/

/-- `b_n = a^n b a^{-n}` in `G_C`, for `n : ℤ`. -/
def bP (n : ℤ) : CollatzGroup := pg ga ^ n * pg gb * pg ga ^ (-n)

theorem ψ_bP (n : ℤ) : ψ (bP n) = bG n := by
  rw [bP, map_mul, map_mul, map_zpow, map_zpow, ψ_of, ψ_of, gensCG_ga, gensCG_gb, bG, bb_eq,
    ← map_zpow, ← map_zpow, ← map_mul, ← map_mul]
  rfl

/-- **Collatz group theorem, integer form in `G_C`**: `⁅c, b_n⁆ = 1 ↔ n ∈ A` for every `n : ℤ`. -/
theorem comm_bP_eq_one_iff (n : ℤ) : ⁅pg gc, bP n⁆ = 1 ↔ n ∈ compOne := by
  rw [← map_eq_one_iff _ ψ_injective, map_commutatorElement, ψ_bP, ψ_of, gensCG_gc,
    commutatorElement_eq_one_iff_mul_comm]
  exact collatz_ac_main n

theorem mk_collatzWord (n : ℕ) :
    PresentedGroup.mk (relSet collatzRels) (FreeGroup.mk (collatzWord n)) = ⁅pg gc, bP n⁆ := by
  apply ψ_injective
  rw [ψ_mk, map_commutatorElement, ψ_bP, ψ_of, gensCG_gc, collatzWord, commutatorElement_def]
  simp only [commC, evalW_cons, evalW_append, evalW_invWord, evalW_gensCG_bnWord, cond_true,
    cond_false, gensCG_gc, mul_assoc]

end Collatz

/-
Axiom check (`lean/scratch-CZ/Axioms1.lean`, 2026-11-30): `isTrivial_collatz_iff`,
`isTrivial_collatzWord_iff'`, `comm_bP_eq_one_iff` depend on [propext, Classical.choice, Quot.sound].
-/
