import QuiverMutation.Gabriel.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Kac's lemma: the number of representations over `F_q` does not depend on the orientation (GAB, K1)

[Kac80] V. G. Kac, *Infinite root systems, representations of graphs and invariant theory*, Invent. Math. 56
(1980), 57–92, §1 (the fixed-point count behind the orientation independence of the numbers of
representations over finite fields; see also [Kac83] LNM 996, §1.15).

For a finite field `F`, a quiver `B0` (arrow-count matrix) and a dimension vector `α`, representations of
dimension `α` are tuples of matrices `M_a ∈ Mat_{αⱼ×αᵢ}(F)` (one per arrow `a : i → j`), and isomorphism
classes are the orbits of `GL_α = Π GL_{αᵢ}(F)` acting by `(g·M)_a = g_j M_a g_i⁻¹`.

`kac_orbits_orientation`: if `B0` and `B1` have the same underlying graph (`ucount`), then the numbers of
`GL_α`-orbits on `Rep_α(B0)` and `Rep_α(B1)` agree.

Proof: Burnside's lemma, `|Fix g| = Π_{a : i → j} q^{dim C(gᵢ, gⱼ)}` with `C(A, B) = {M | B M = M A}`, and
`dim C(A, B) = dim C(B, A)` (`finrank_interSp_comm`: transposition identifies `C(B, A)` with
`C(Aᵀ, Bᵀ)`, and the matrix of `M ↦ BᵀM − MAᵀ` is the transpose of the matrix of `M ↦ BM − MA`).
-/

namespace QuiverMutation.Gabriel

open Matrix Module

/-! ### Intertwiner spaces -/

section Inter

variable {F : Type} [Field F] {a b : ℕ}

/-- The intertwiners `{M | B M = M A}` from `(Fᵃ, A)` to `(Fᵇ, B)`. -/
def interSp (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    Submodule F (Matrix (Fin b) (Fin a) F) where
  carrier := {M | B * M = M * A}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul, hx]

lemma mem_interSp {A : Matrix (Fin a) (Fin a) F} {B : Matrix (Fin b) (Fin b) F}
    {M : Matrix (Fin b) (Fin a) F} : M ∈ interSp A B ↔ B * M = M * A := Iff.rfl

/-- The matrix of `M ↦ B M − M A`, indexed by `Fin b × Fin a`. -/
def lmat (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    Matrix (Fin b × Fin a) (Fin b × Fin a) F :=
  fun p q => B p.1 q.1 * (if p.2 = q.2 then 1 else 0) - (if p.1 = q.1 then 1 else 0) * A q.2 p.2

lemma lmat_transpose (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    (lmat A B)ᵀ = lmat Aᵀ Bᵀ := by
  ext p q
  simp only [transpose_apply, lmat, @eq_comm _ q.2 p.2, @eq_comm _ q.1 p.1]

/-- Flattening `Mat_{b×a} ≃ F^{b×a}`. -/
def flatE : Matrix (Fin b) (Fin a) F ≃ₗ[F] (Fin b × Fin a → F) where
  toFun M p := M p.1 p.2
  invFun v i j := v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma lmat_mulVec_flat (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F)
    (M : Matrix (Fin b) (Fin a) F) : lmat A B *ᵥ flatE M = flatE (B * M - M * A) := by
  funext p
  simp only [mulVec, dotProduct, lmat, flatE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    sub_apply, mul_apply, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_ite_eq, Finset.mul_sum, eq_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

lemma finrank_interSp (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    finrank F (interSp A B) + (lmat A B).rank = b * a := by
  have hker : (interSp A B).map
      (flatE (F := F) (a := a) (b := b) : Matrix (Fin b) (Fin a) F →ₗ[F] (Fin b × Fin a → F)) =
      LinearMap.ker (lmat A B).mulVecLin := by
    ext v
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, mulVecLin_apply, mem_interSp]
    have h := lmat_mulVec_flat A B (flatE.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h, LinearEquiv.map_eq_zero_iff, sub_eq_zero]
  have h1 := LinearEquiv.finrank_map_eq (flatE (F := F) (a := a) (b := b)) (interSp A B)
  have h2 := LinearMap.finrank_range_add_finrank_ker (lmat A B).mulVecLin
  rw [Matrix.rank]
  rw [hker] at h1
  rw [← h1]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  omega

/-- **`dim C(A, B) = dim C(B, A)`.** -/
theorem finrank_interSp_comm (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    finrank F (interSp A B) = finrank F (interSp B A) := by
  have htr : (interSp B A).map (transposeLinearEquiv (Fin a) (Fin b) F F : _ →ₗ[F] _) =
      interSp Aᵀ Bᵀ := by
    ext M
    rw [Submodule.mem_map_equiv, mem_interSp, mem_interSp]
    simp only [transposeLinearEquiv_symm, transposeLinearEquiv_apply]
    constructor
    · intro h
      have := congrArg transpose h
      simp only [transpose_mul, transpose_transpose] at this
      exact this.symm
    · intro h
      have := congrArg transpose h
      simp only [transpose_mul, transpose_transpose] at this
      exact this.symm
  have e1 := LinearEquiv.finrank_map_eq (transposeLinearEquiv (Fin a) (Fin b) F F) (interSp B A)
  rw [htr] at e1
  have h1 := finrank_interSp A B
  have h2 := finrank_interSp Aᵀ Bᵀ
  rw [← lmat_transpose, rank_transpose] at h2
  omega

end Inter

/-! ### Counting orbits -/

section Count

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Representations of dimension `α` of the quiver `B0`: one matrix `Mat_{αⱼ×αᵢ}(F)` per arrow `i → j`. -/
abbrev RepSp (B0 : Mat n) (α : Fin n → ℕ) := (p : ST.Arrow B0) → Matrix (Fin (α p.2.1)) (Fin (α p.1)) F

/-- `GL_α = Π GL_{αᵢ}(F)`. -/
abbrev GLα (α : Fin n → ℕ) := (i : Fin n) → GL (Fin (α i)) F

variable {F}

/-- The matrix of `gᵢ`. -/
abbrev gm {α : Fin n → ℕ} (g : GLα F α) (i : Fin n) : Matrix (Fin (α i)) (Fin (α i)) F :=
  ((g i : GL (Fin (α i)) F) : Matrix (Fin (α i)) (Fin (α i)) F)

/-- The matrix of `gᵢ⁻¹`. -/
abbrev gmi {α : Fin n → ℕ} (g : GLα F α) (i : Fin n) : Matrix (Fin (α i)) (Fin (α i)) F :=
  (((g i)⁻¹ : GL (Fin (α i)) F) : Matrix (Fin (α i)) (Fin (α i)) F)

lemma gmi_mul_gm {α : Fin n → ℕ} (g : GLα F α) (i : Fin n) : gmi g i * gm g i = 1 := by
  simp only [gmi, gm, ← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma gm_mul_gmi {α : Fin n → ℕ} (g : GLα F α) (i : Fin n) : gm g i * gmi g i = 1 := by
  simp only [gmi, gm, ← Units.val_mul, mul_inv_cancel, Units.val_one]

variable (F) in
/-- Change of basis: `(g·M)_a = g_j M_a g_i⁻¹` for `a : i → j`. -/
instance repAction (B0 : Mat n) (α : Fin n → ℕ) : MulAction (GLα F α) (RepSp F B0 α) where
  smul g M p := gm g p.2.1 * M p * gmi g p.1
  one_smul M := by
    funext p
    show gm 1 p.2.1 * M p * gmi 1 p.1 = M p
    simp [gm, gmi]
  mul_smul g h M := by
    funext p
    show gm (g * h) p.2.1 * M p * gmi (g * h) p.1 =
      gm g p.2.1 * (gm h p.2.1 * M p * gmi h p.1) * gmi g p.1
    simp only [gm, gmi, Pi.mul_apply, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

lemma rep_smul_apply {B0 : Mat n} {α : Fin n → ℕ} (g : GLα F α) (M : RepSp F B0 α) (p : ST.Arrow B0) :
    (g • M) p = gm g p.2.1 * M p * gmi g p.1 := rfl

lemma mem_fixedBy_rep {B0 : Mat n} {α : Fin n → ℕ} (g : GLα F α) (M : RepSp F B0 α) :
    M ∈ MulAction.fixedBy (RepSp F B0 α) g ↔ ∀ p : ST.Arrow B0, M p ∈ interSp (gm g p.1) (gm g p.2.1) := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h p
    have := congrFun h p
    rw [rep_smul_apply] at this
    rw [mem_interSp]
    calc gm g p.2.1 * M p = gm g p.2.1 * M p * gmi g p.1 * gm g p.1 := by
          rw [Matrix.mul_assoc _ (gmi g p.1), gmi_mul_gm, Matrix.mul_one]
      _ = M p * gm g p.1 := by rw [this]
  · intro h
    funext p
    rw [rep_smul_apply, (mem_interSp.1 (h p)), Matrix.mul_assoc, gm_mul_gmi, Matrix.mul_one]

/-- The fixed points of `g` are the tuples of intertwiners. -/
def fixedEquiv {B0 : Mat n} {α : Fin n → ℕ} (g : GLα F α) :
    MulAction.fixedBy (RepSp F B0 α) g ≃ ((p : ST.Arrow B0) → interSp (gm g p.1) (gm g p.2.1)) where
  toFun M p := ⟨M.1 p, (mem_fixedBy_rep g M.1).1 M.2 p⟩
  invFun N := ⟨fun p => (N p).1, (mem_fixedBy_rep g _).2 fun p => (N p).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponent `Σ_{a : i → j} dim C(gᵢ, gⱼ)`. -/
noncomputable def fixExp (B0 : Mat n) {α : Fin n → ℕ} (g : GLα F α) : ℕ :=
  ∑ i, ∑ j, (B0 i j).toNat * finrank F (interSp (gm g i) (gm g j))

lemma natCard_fixedBy (B0 : Mat n) {α : Fin n → ℕ} (g : GLα F α) :
    Nat.card (MulAction.fixedBy (RepSp F B0 α) g) = Fintype.card F ^ fixExp B0 g := by
  classical
  rw [Nat.card_congr (fixedEquiv g), Nat.card_pi]
  have hc : ∀ p : ST.Arrow B0, Nat.card (interSp (gm g p.1) (gm g p.2.1)) =
      Fintype.card F ^ finrank F (interSp (gm g p.1) (gm g p.2.1)) := fun p => by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  simp only [hc]
  rw [Finset.prod_pow_eq_pow_sum, fixExp, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∑ _y : Fin (B0 i j).toNat, finrank F (interSp (gm g i) (gm g j))
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The fixed-point exponent depends only on the underlying graph** (`dim C(A, B) = dim C(B, A)`). -/
lemma fixExp_eq {B0 B1 : Mat n} (h : ∀ i j, ucount B0 i j = ucount B1 i j) {α : Fin n → ℕ}
    (g : GLα F α) : fixExp B0 g = fixExp B1 g := by
  set d : Fin n → Fin n → ℕ := fun i j => finrank F (interSp (gm g i) (gm g j)) with hd
  have hsymm : ∀ i j, d i j = d j i := fun i j => finrank_interSp_comm _ _
  have key : ∀ B : Mat n, 2 * fixExp B g = ∑ i, ∑ j, ucount B i j * d i j := fun B => by
    unfold fixExp
    simp only [ucount, add_mul, Finset.sum_add_distrib, two_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm]
  have h0 := key B0
  have h1 := key B1
  simp only [h] at h0
  omega

/-- **Kac's lemma** [Kac80, §1]: over a finite field, the number of isomorphism classes of
representations of dimension `α` (the number of `GL_α`-orbits on `Rep_α`) depends only on the underlying
graph of the quiver, not on its orientation. -/
theorem kac_orbits_orientation {B0 B1 : Mat n} (h : ∀ i j, ucount B0 i j = ucount B1 i j)
    (α : Fin n → ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (GLα F α) (RepSp F B0 α)) =
      Nat.card (MulAction.orbitRel.Quotient (GLα F α) (RepSp F B1 α)) := by
  classical
  have hb : ∀ B : Mat n, Nat.card (MulAction.orbitRel.Quotient (GLα F α) (RepSp F B α)) *
      Fintype.card (GLα F α) = ∑ g : GLα F α, Fintype.card F ^ fixExp B g := fun B => by
    have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (GLα F α) (RepSp F B α)
    rw [show Nat.card (MulAction.orbitRel.Quotient (GLα F α) (RepSp F B α)) =
      Fintype.card (Quotient (MulAction.orbitRel (GLα F α) (RepSp F B α))) from
        Nat.card_eq_fintype_card, ← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Nat.card_eq_fintype_card, natCard_fixedBy]
  have h0 := hb B0
  have h1 := hb B1
  simp only [fixExp_eq h] at h0
  rw [← h1] at h0
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h0

end Count

end QuiverMutation.Gabriel
