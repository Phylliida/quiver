import QuiverMutation.SmallCancel.QuiverJ
import QuiverMutation.Tang.ComputabilitySC2

/-!
# Computability of the `3(r+1)` target quivers (SC-M6)

The analogue of `Tang/ComputabilitySC2.lean` for `QuiverJ.lean`: `u ↦ tgtJ rels h u` is primrec
(`primrec_tgtJ`), hence an undecidable word problem gives an undecidable mutation class of `srcJ rels h`
(`undecidable_quiverJ`).
-/

namespace SmallCancel.QuiverJ

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ Tang QuiverMutation Matrix WordProblem

variable {k : ℕ} (rels : List (Word k)) (h : Fin (k + 1) → List (Fin 3))

/-- The word of a signed letter of `G`. -/
def letJ (p : Fin k × Bool) : W2 :=
  if p.2 then hFtw h p.1.castSucc else invA (hFtw h p.1.castSucc)

/-- Its matrix. -/
def lmS (p : Fin k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := repF2.wmat (letJ h p)

/-- The matrix of its inverse word. -/
def lmI (p : Fin k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := repF2.wmat (invA (letJ h p))

lemma substJ_liftW (u : Word k) : substJ (hFtw h) (liftW u) = u.flatMap (letJ h) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    simp only [liftW, List.map_cons, substJ, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

lemma wmat_flatMapJ (f : Fin k × Bool → W2) (u : Word k) :
    repF2.wmat (u.flatMap f) = (u.map fun p => repF2.wmat (f p)).prod := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [List.flatMap_cons, repF2.wmat_append, ih, List.map_cons, List.prod_cons]

lemma invA_append (a b : W2) : invA (a ++ b) = invA b ++ invA a := by
  simp [invA]

lemma invA_flatMap (f : Fin k × Bool → W2) (u : Word k) :
    invA (u.flatMap f) = u.reverse.flatMap fun p => invA (f p) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [List.flatMap_cons, invA_append, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton]

lemma wmat_commJW (u : Word k) :
    repF2.wmat (commJW (hFtw h) u) = repF2.wmat (hFtw h (Fin.last k)) * (u.map (lmS h)).prod *
      repF2.wmat (invA (hFtw h (Fin.last k))) * (u.reverse.map (lmI h)).prod := by
  rw [commJW, repF2.wmat_append, repF2.wmat_append, repF2.wmat_append, substJ_liftW, wmat_flatMapJ,
    invA_flatMap, wmat_flatMapJ]
  rfl

theorem primrec_wmat_commJW :
    Primrec fun u : Word k => (repF2.wmat (commJW (hFtw h) u) : Fin 2 → Fin 2 → ℤ) := by
  have hP := primrec_prod_map (lmS h)
  have hQ := (primrec_prod_map (lmI h)).comp (Primrec.list_reverse (α := Fin k × Bool))
  have mul := primrec_finMatMul (n := 2)
  have hh := mul.comp (mul.comp (mul.comp
    (Primrec.const ((repF2.wmat (hFtw h (Fin.last k)) : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 2 → ℤ)) hP)
    (Primrec.const ((repF2.wmat (invA (hFtw h (Fin.last k))) : Matrix (Fin 2) (Fin 2) ℤ) :
      Fin 2 → Fin 2 → ℤ))) hQ
  refine hh.of_eq fun u => ?_
  rw [wmat_commJW]
  rfl

lemma YJ_eq_YofP (u : Word k) : YJ rels h u = YofP (vJG rels h) (repF2.wmat (commJW (hFtw h) u)) := rfl

attribute [local irreducible] kappaSC0 kappaSC quiverOfSC2m

/-- **`u ↦ tgtJ rels h u` is primrec.** -/
theorem primrec_tgtJ : Primrec fun u : Word k => tgtJ rels h u := by
  refine primrec_mat_of_entry ?_
  set v := vJG rels h
  set N := NSC2of (GJ rels h).length
  have hW := primrec_wmat_commJW h
  have hk0' : Primrec fun ij : Fin N × Fin N => kappaSC0 v ij.1 ij.2 := Primrec.dom_finite _
  have hk0 : Primrec fun p : (Word k × Fin N) × Fin N => kappaSC0 v p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin N × Fin N) × V4 => kappaSC v z.1.1 z.1.2 z.2 := Primrec.dom_finite _
  have hin : Primrec₂ fun (x : ((Word k × Fin N) × Fin N) × Fin 2) (b : Fin 2) =>
      kappaSC v x.1.1.2 x.1.2 (x.2, b) * repF2.wmat (commJW (hFtw h) x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (Word k × Fin N) × Fin N) (a : Fin 2) =>
      ∑ b : Fin 2, kappaSC v p.1.2 p.2 (a, b) * repF2.wmat (commJW (hFtw h) p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  show _ = quiverOfSC2m v (YofP v (repF2.wmat (commJW (hFtw h) p.1.1))) p.1.2 p.2
  rw [quiverOfSC2m_affine, Fintype.sum_prod_type]

/-- **Undecidable word problem ⇒ undecidable mutation class** of the `12 (r + 1) + 4`-vertex source quiver. -/
theorem undecidable_quiverJ {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (heven : ∀ j, Even (h j).length) (hodd : Odd rels.length)
    (hspan : ∀ z, (∀ i, Tang.bil z (vJG rels h i) = 0) → z = 0)
    (hund : ¬ ComputablePred fun u : Word k => IsTrivial rels u) :
    IsSkew (srcJ rels h) ∧
      ¬ ComputablePred (fun B : Mat (NSC2of (GJ rels h).length) => MutEquiv (srcJ rels h) B) := by
  refine ⟨quiverOfSC2m_skew _ (repF2.frameHyp_vJ (by rw [length_GJ]; omega) hspan) _, fun hq => hund ?_⟩
  have hr : (fun u : Word k => IsTrivial rels u) ≤₀
      (fun B : Mat (NSC2of (GJ rels h).length) => MutEquiv (srcJ rels h) B) :=
    ⟨fun u => tgtJ rels h u, (primrec_tgtJ rels h).to_comp,
      fun u => isTrivial_iff_mutEquivJ rels h hW hred heven hodd hspan u⟩
  exact ComputablePred.computable_of_manyOneReducible hr hq

end SmallCancel.QuiverJ
