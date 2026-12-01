import QuiverMutation.NormRoute.ComputN
import QuiverMutation.Tang.Stage3.Instance3
import QuiverMutation.Tang.Stage3.Member2

/-!
# The two-row norm-route quiver instance, `4 (r + 6) + 2` vertices (norm route, N4)

The chain `normThm → mem_NJ_iff_refl2 → refl2_iff_mutEquivSC3E` (`Tang/Stage3/`), with the same normals and pairing
matrix as `QuiverN.lean`:

* `lam_iso`: `Λ(W, 1)` is a `bil`-isometry when `det W = 1`;
* `expQ_zW`: `z_u` has `T`-exponent `0` (it is a commutator);
* **`isTrivial_iff_mutEquivN3`**: `u = 1 ↔ srcN3 ∼ tgtN3 u` on `4 (r + 6) + 2` vertices;
* `primrec_tgtN3`, **`undecidable_quiverN3`**.
-/

namespace NormRoute

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ Tang QuiverMutation Matrix
  WordProblem
open scoped commutatorElement

/-! ### Isometry and exponent -/

theorem lam_iso (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det = 1) :
    ∀ x y, Tang.bil (Lam W 1 *ᵥ x) (Lam W 1 *ᵥ y) = Tang.bil x y := by
  intro x y
  rw [Matrix.det_fin_two] at hW
  simp only [Tang.bil, Lam, adj2, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), neg_zero, mul_zero, mul_one, add_zero, zero_add]
  linear_combination (x (0, 0) * y (1, 1) - x (0, 1) * y (1, 0) - x (1, 0) * y (0, 1) + x (1, 1) * y (0, 0)) * hW

theorem repF2_mat0 : repF2.mat 0 = !![1, 0; 4, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [repF2, gmatH]

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

theorem expQ_zW (u : Word k) : expQ (0 : Fin 2) (FreeGroup.mk (zW ξ u)) = 1 := by
  rw [zW, mk_tgW, mk_commJW, map_commutatorElement, map_commutatorElement, commutatorElement_def]
  generalize expQ (0 : Fin 2) (κ (sigma (hFn ξ) (FreeGroup.of (Fin.last k)))) = a
  generalize expQ (0 : Fin 2) (κ (sigma (hFn ξ) (TheoremJ.lam (FreeGroup.mk u)))) = b
  rw [mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]

/-! ### The instance -/

/-- The two-row source quiver. -/
def srcN3 : Mat (NSC3of (GN rels ξ).length) := quiverOfSC3E (EN rels ξ) fun c => fRow (vN rels ξ) (Y3 c)

/-- The two-row target quiver of `u`. -/
def tgtN3 (u : Word k) : Mat (NSC3of (GN rels ξ).length) :=
  quiverOfSC3E (EN rels ξ) fun c => fRow (vN rels ξ) (LN ξ u *ᵥ Y3 c)

theorem NSC3of_GN : NSC3of (GN rels ξ).length = 4 * rels.length + 26 := by
  rw [NSC3of_eq, length_GN]; ring

theorem vN_one : vN rels ξ ⟨0, by rw [length_GN]; omega⟩ = vec2 1 := by
  show vec2 (repF2.wmat []) = vec2 1
  rfl

/-- **The norm theorem + the two-row quiver**: `u = 1` in `⟨Fin k | rels⟩` iff the source and target quivers
(`4 (r + 6) + 2` vertices) are mutation equivalent. -/
theorem isTrivial_iff_mutEquivN3 {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·))
    (hodd : Odd rels.length) (u : Word k) :
    IsTrivial rels u ↔ MutEquiv (srcN3 rels ξ) (tgtN3 rels ξ u) := by
  rw [normThm rels ξ hW hred u, repF2.mem_NJ_iff_refl2 0 repF2_mat0 (hasGensJ_TLN rels ξ) _ (expQ_zW ξ u)]
  have h3 : 3 ≤ (GN rels ξ).length := by rw [length_GN]; omega
  exact refl2_iff_mutEquivSC3E (frameHyp_vN rels ξ) (admE_EN rels ξ) (EN_inj rels ξ hodd) h3
    (repF2.vJ_mod4 _) ⟨_, vN_one rels ξ⟩ _ _ (repF2.lamJ_mul_inv _) (repF2.lamJ_inv_mul _) (repF2.lamJ_mod4 _)
    (lam_iso _ (repF2.det_wmat _))

/-! ### Computability -/

section AffineE3

variable {m : ℕ} (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (v : Fin m → V4 → ℤ)

lemma MSC3E_affine (d d' : Fin 2 → Fin m × Bool → ℤ) (c : ℤ) (x y : ISC3 m) :
    MSC E (noMark m) (d + c • d') F3 x y =
      MSC E (noMark m) d F3 x y + c * (MSC E (noMark m) d' F3 x y - MSC E (noMark m) 0 F3 x y) := by
  rcases x with a | (e | r) <;> rcases y with b | (e' | r')
  · simp
  · exact e'.elim
  · simp; ring
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · simp; ring
  · exact e'.elim
  · simp

lemma quiverOfSC3E_apply (d : Fin 2 → Fin m × Bool → ℤ) (i j : Fin (NSC3of m)) :
    quiverOfSC3E E d i j = scale (lamG (p3 m)) (MSC E (noMark m) d F3) ((eSC3g m).symm i) ((eSC3g m).symm j) :=
  rfl

lemma quiverOfSC3E_sum (s : Finset V4) (c : V4 → ℤ) (D : V4 → Fin 2 → Fin m × Bool → ℤ)
    (i j : Fin (NSC3of m)) :
    quiverOfSC3E E (∑ q ∈ s, c q • D q) i j =
      quiverOfSC3E E 0 i j + ∑ q ∈ s, c q * (quiverOfSC3E E (D q) i j - quiverOfSC3E E 0 i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • D a)]
    simp only [quiverOfSC3E_apply, scale_apply] at ih ⊢
    rw [MSC3E_affine, mul_add, ih]
    ring

/-- The two target rows as a function of a `2 × 2` matrix `W`. -/
def YofP3 (W : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin m × Bool → ℤ := fun c => fRow v (Lam W 1 *ᵥ Y3 c)

lemma YofP3_add (A B : Matrix (Fin 2) (Fin 2) ℤ) : YofP3 v (A + B) = YofP3 v A + YofP3 v B := by
  funext c
  simp only [YofP3, Lam_add_left, add_mulVec, fRow_add, Pi.add_apply]

lemma YofP3_smul (c : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : YofP3 v (c • A) = c • YofP3 v A := by
  funext c'
  simp only [YofP3, Lam_smul_left, smul_mulVec, fRow_smul, Pi.smul_apply]

lemma YofP3_zero : YofP3 v 0 = 0 := by
  simpa using YofP3_smul v 0 0

lemma YofP3_eq_sum (W : Matrix (Fin 2) (Fin 2) ℤ) :
    YofP3 v W = ∑ q : V4, W q.1 q.2 • YofP3 v (ebasis q) := by
  classical
  conv_lhs => rw [eq_sum_ebasis W]
  induction (Finset.univ : Finset V4) using Finset.induction_on with
  | empty => simpa using YofP3_zero v
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, YofP3_add, YofP3_smul, ih]

/-- The constant part of the entries. -/
def kappaE30 (i j : Fin (NSC3of m)) : ℤ := quiverOfSC3E E 0 i j

/-- The coefficient of `W q` in the entries. -/
def kappaE3 (i j : Fin (NSC3of m)) (q : V4) : ℤ :=
  quiverOfSC3E E (YofP3 v (ebasis q)) i j - quiverOfSC3E E 0 i j

theorem quiverOfSC3E_affine (W : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin (NSC3of m)) :
    quiverOfSC3E E (YofP3 v W) i j = kappaE30 E i j + ∑ q : V4, kappaE3 E v i j q * W q.1 q.2 := by
  rw [YofP3_eq_sum, quiverOfSC3E_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => mul_comm _ _)

end AffineE3

attribute [local irreducible] kappaE30 kappaE3 quiverOfSC3E

/-- **`u ↦ tgtN3 rels ξ u` is primrec.** -/
theorem primrec_tgtN3 : Primrec fun u : Word k => tgtN3 rels ξ u := by
  refine primrec_mat_of_entry ?_
  set v := vN rels ξ
  set E := EN rels ξ
  set N := NSC3of (GN rels ξ).length
  have hW := primrec_wmat_zW ξ
  have hk0' : Primrec fun ij : Fin N × Fin N => kappaE30 E ij.1 ij.2 := Primrec.dom_finite _
  have hk0 : Primrec fun p : (Word k × Fin N) × Fin N => kappaE30 E p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin N × Fin N) × V4 => kappaE3 E v z.1.1 z.1.2 z.2 := Primrec.dom_finite _
  have hin : Primrec₂ fun (x : ((Word k × Fin N) × Fin N) × Fin 2) (b : Fin 2) =>
      kappaE3 E v x.1.1.2 x.1.2 (x.2, b) * repF2.wmat (zW ξ x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (Word k × Fin N) × Fin N) (a : Fin 2) =>
      ∑ b : Fin 2, kappaE3 E v p.1.2 p.2 (a, b) * repF2.wmat (zW ξ p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  show _ = quiverOfSC3E E (YofP3 v (repF2.wmat (zW ξ p.1.1))) p.1.2 p.2
  rw [quiverOfSC3E_affine, Fintype.sum_prod_type]

/-- **Undecidable word problem ⇒ undecidable mutation class** of the `4 (r + 6) + 2`-vertex source quiver. -/
theorem undecidable_quiverN3 {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·))
    (hodd : Odd rels.length) (hund : ¬ ComputablePred fun u : Word k => IsTrivial rels u) :
    IsSkew (srcN3 rels ξ) ∧
      ¬ ComputablePred (fun B : Mat (NSC3of (GN rels ξ).length) => MutEquiv (srcN3 rels ξ) B) := by
  refine ⟨quiverOfSC3E_skew _ (frameHyp_vN rels ξ) (admE_EN rels ξ) _, fun hq => hund ?_⟩
  have hr : (fun u : Word k => IsTrivial rels u) ≤₀
      (fun B : Mat (NSC3of (GN rels ξ).length) => MutEquiv (srcN3 rels ξ) B) :=
    ⟨fun u => tgtN3 rels ξ u, (primrec_tgtN3 rels ξ).to_comp,
      fun u => isTrivial_iff_mutEquivN3 rels ξ hW hred hodd u⟩
  exact ComputablePred.computable_of_manyOneReducible hr hq

end NormRoute
