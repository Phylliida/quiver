import QuiverMutation.NormRoute.QuiverN
import QuiverMutation.SmallCancel.ComputJ

/-!
# Computability of the norm-route target quivers (norm route, N3)

The analogue of `SmallCancel/ComputJ.lean` for `QuiverN.lean`: `u ↦ tgtN rels ξ u` is primrec (`primrec_tgtN`), so
an undecidable word problem gives an undecidable mutation class of `srcN rels ξ` (`undecidable_quiverN`).
-/

namespace NormRoute

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ Tang QuiverMutation Matrix
  WordProblem

/-! ### Affine dependence of `quiverOfSC2E` on the data rows -/

section AffineE

variable {m : ℕ} (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (v : Fin m → V4 → ℤ)

lemma MSC2E_affine (d d' : V4 → Fin m × Bool → ℤ) (c : ℤ) (x y : ISC2 m) :
    MSC E (noMark m) (d + c • d') FSC2 x y =
      MSC E (noMark m) d FSC2 x y +
        c * (MSC E (noMark m) d' FSC2 x y - MSC E (noMark m) 0 FSC2 x y) := by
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

lemma quiverOfSC2E_apply (d : V4 → Fin m × Bool → ℤ) (i j : Fin (NSC2of m)) :
    quiverOfSC2E E d i j = scale (lamG (p2 m)) (MSC E (noMark m) d FSC2)
      ((eSC2g m).symm i) ((eSC2g m).symm j) := rfl

lemma quiverOfSC2E_sum (s : Finset V4) (c : V4 → ℤ) (D : V4 → V4 → Fin m × Bool → ℤ)
    (i j : Fin (NSC2of m)) :
    quiverOfSC2E E (∑ q ∈ s, c q • D q) i j =
      quiverOfSC2E E 0 i j + ∑ q ∈ s, c q * (quiverOfSC2E E (D q) i j - quiverOfSC2E E 0 i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • D a)]
    simp only [quiverOfSC2E_apply, scale_apply] at ih ⊢
    rw [MSC2E_affine, mul_add, ih]
    ring

/-- The constant part of the entries. -/
def kappaE0 (i j : Fin (NSC2of m)) : ℤ := quiverOfSC2E E 0 i j

/-- The coefficient of `W q` in the entries. -/
def kappaE (i j : Fin (NSC2of m)) (q : V4) : ℤ :=
  quiverOfSC2E E (YofP v (ebasis q)) i j - quiverOfSC2E E 0 i j

theorem quiverOfSC2E_affine (W : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin (NSC2of m)) :
    quiverOfSC2E E (YofP v W) i j = kappaE0 E i j + ∑ q : V4, kappaE E v i j q * W q.1 q.2 := by
  rw [YofP_eq_sum, quiverOfSC2E_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => mul_comm _ _)

end AffineE

/-! ### The matrix of `z_u` -/

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

/-- The word of a signed letter of `G` (in `c, d`). -/
def letN (p : Fin k × Bool) : W2 := if p.2 then hFn ξ p.1.castSucc else invA (hFn ξ p.1.castSucc)

/-- The matrix of its `κ`-image. -/
def lmN (p : Fin k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := repF2.wmat (tgW (letN ξ p))

/-- The matrix of the `κ`-image of its inverse. -/
def lmNI (p : Fin k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := repF2.wmat (tgW (invA (letN ξ p)))

lemma substJ_liftW_hFn (u : Word k) : substJ (hFn ξ) (liftW u) = u.flatMap (letN ξ) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    simp only [liftW, List.map_cons, substJ, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

lemma tgW_append (a b : W2) : tgW (a ++ b) = tgW a ++ tgW b := List.flatMap_append

lemma tgW_flatMap (f : Fin k × Bool → W2) (u : Word k) : tgW (u.flatMap f) = u.flatMap fun p => tgW (f p) := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [List.flatMap_cons, tgW_append, ih, List.flatMap_cons]

lemma wmat_zW (u : Word k) :
    repF2.wmat (zW ξ u) = repF2.wmat (tgW (hFn ξ (Fin.last k))) * (u.map (lmN ξ)).prod *
      repF2.wmat (tgW (invA (hFn ξ (Fin.last k)))) * (u.reverse.map (lmNI ξ)).prod := by
  rw [zW, commJW, tgW_append, tgW_append, tgW_append, repF2.wmat_append, repF2.wmat_append, repF2.wmat_append,
    substJ_liftW_hFn, tgW_flatMap, wmat_flatMapJ, invA_flatMap, tgW_flatMap, wmat_flatMapJ]
  rfl

theorem primrec_wmat_zW : Primrec fun u : Word k => (repF2.wmat (zW ξ u) : Fin 2 → Fin 2 → ℤ) := by
  have hP := primrec_prod_map (lmN ξ)
  have hQ := (primrec_prod_map (lmNI ξ)).comp (Primrec.list_reverse (α := Fin k × Bool))
  have mul := primrec_finMatMul (n := 2)
  have hh := mul.comp (mul.comp (mul.comp
    (Primrec.const ((repF2.wmat (tgW (hFn ξ (Fin.last k))) : Matrix (Fin 2) (Fin 2) ℤ) :
      Fin 2 → Fin 2 → ℤ)) hP)
    (Primrec.const ((repF2.wmat (tgW (invA (hFn ξ (Fin.last k)))) : Matrix (Fin 2) (Fin 2) ℤ) :
      Fin 2 → Fin 2 → ℤ))) hQ
  refine hh.of_eq fun u => ?_
  rw [wmat_zW]
  rfl

attribute [local irreducible] kappaE0 kappaE quiverOfSC2E

/-- **`u ↦ tgtN rels ξ u` is primrec.** -/
theorem primrec_tgtN : Primrec fun u : Word k => tgtN rels ξ u := by
  refine primrec_mat_of_entry ?_
  set v := vN rels ξ
  set E := EN rels ξ
  set N := NSC2of (GN rels ξ).length
  have hW := primrec_wmat_zW ξ
  have hk0' : Primrec fun ij : Fin N × Fin N => kappaE0 E ij.1 ij.2 := Primrec.dom_finite _
  have hk0 : Primrec fun p : (Word k × Fin N) × Fin N => kappaE0 E p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin N × Fin N) × V4 => kappaE E v z.1.1 z.1.2 z.2 := Primrec.dom_finite _
  have hin : Primrec₂ fun (x : ((Word k × Fin N) × Fin N) × Fin 2) (b : Fin 2) =>
      kappaE E v x.1.1.2 x.1.2 (x.2, b) * repF2.wmat (zW ξ x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (Word k × Fin N) × Fin N) (a : Fin 2) =>
      ∑ b : Fin 2, kappaE E v p.1.2 p.2 (a, b) * repF2.wmat (zW ξ p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  show _ = quiverOfSC2E E (YofP v (repF2.wmat (zW ξ p.1.1))) p.1.2 p.2
  rw [quiverOfSC2E_affine, Fintype.sum_prod_type]

/-- **Undecidable word problem ⇒ undecidable mutation class** of the `4 (r + 6) + 4`-vertex source quiver. -/
theorem undecidable_quiverN {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·))
    (hodd : Odd rels.length) (hund : ¬ ComputablePred fun u : Word k => IsTrivial rels u) :
    IsSkew (srcN rels ξ) ∧
      ¬ ComputablePred (fun B : Mat (NSC2of (GN rels ξ).length) => MutEquiv (srcN rels ξ) B) := by
  refine ⟨quiverOfSC2E_skew _ (frameHyp_vN rels ξ) (admE_EN rels ξ) _, fun hq => hund ?_⟩
  have hr : (fun u : Word k => IsTrivial rels u) ≤₀
      (fun B : Mat (NSC2of (GN rels ξ).length) => MutEquiv (srcN rels ξ) B) :=
    ⟨fun u => tgtN rels ξ u, (primrec_tgtN rels ξ).to_comp,
      fun u => isTrivial_iff_mutEquivN rels ξ hW hred hodd u⟩
  exact ComputablePred.computable_of_manyOneReducible hr hq

end NormRoute
