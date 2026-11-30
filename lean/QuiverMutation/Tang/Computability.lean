import QuiverMutation.Tang.Instance
import QuiverMutation.Tang.REMutEquiv

/-!
# Computability of the instance quivers (first part of Q12)

Milestone Q12 (first part) of `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.9.3.

* `primrec_wmat_commW`: `u ↦ wmat (commW u)` is primrec (as `Fin 2 → Fin 2 → ℤ`). The word `commW u`
  is `x · subst u · x⁻¹ · (subst u)⁻¹`; its matrix is a product of two constants and two folds over `u`
  (no `adj2` identity is needed: the inverse part is a fold over `u.reverse`).
* `quiverOf_affine`: the entries of `quiverOf rels (YT rels u)` are affine in the entries of
  `wmat (commW u)`, with constant coefficients `kappa0`, `kappa`.
* `primrec_quiverOf_YT`: `u ↦ quiverOf rels (YT rels u)` is primrec.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Products of 2×2 matrices along lists -/

/-- `l ↦ (l.map g).prod` is primrec for a finite primcodable `β`. -/
theorem primrec_prod_map {β : Type*} [Primcodable β] [Finite β]
    (g : β → Matrix (Fin 2) (Fin 2) ℤ) :
    Primrec fun l : List β => (((l.map g).prod : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 2 → ℤ) := by
  have hg : Primrec fun b : β => (g b : Fin 2 → Fin 2 → ℤ) := Primrec.dom_finite _
  have h := Primrec.list_foldl (f := fun l : List β => l)
    (g := fun _ => ((1 : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 2 → ℤ))
    (h := fun _ p => (fun i j => ∑ m, p.1 i m * g p.2 m j : Fin 2 → Fin 2 → ℤ))
    Primrec.id (Primrec.const _)
    (primrec_finMatMul.comp (Primrec.fst.comp Primrec.snd) (hg.comp (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun l => ?_
  rw [List.prod_eq_foldl, List.foldl_map]
  rfl

/-! ### The matrix of `commW u` -/

section Words

variable {k : ℕ}

/-- The matrix of the substituted letter. -/
def lmS (p : Fin k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := wmat (substW [p])

/-- The matrix of the inverse of the substituted letter. -/
def lmI (p : Fin k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := wmat (invW (substW [p]))

lemma substW_cons (p : Fin k × Bool) (u : WordProblem.Word k) :
    substW (p :: u) = substW [p] ++ substW u := by
  simp [substW]

lemma invW_append (a b : GWord k) : invW (a ++ b) = invW b ++ invW a := by
  simp [invW]

lemma wmat_substW (u : WordProblem.Word k) : wmat (substW u) = (u.map lmS).prod := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [substW_cons, wmat_append, ih, List.map_cons, List.prod_cons]; rfl

lemma wmat_invW_substW (u : WordProblem.Word k) :
    wmat (invW (substW u)) = (u.reverse.map lmI).prod := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [substW_cons, invW_append, wmat_append, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    rfl

lemma wmat_commW (u : WordProblem.Word k) :
    wmat (commW u) = wmat [((.x : Gen k), true)] * wmat (substW u) * wmat [((.x : Gen k), false)] *
      wmat (invW (substW u)) := by
  simp only [commW, wmat_append]

/-- `u ↦ wmat (commW u)` is primrec. -/
theorem primrec_wmat_commW :
    Primrec fun u : WordProblem.Word k => (wmat (commW u) : Fin 2 → Fin 2 → ℤ) := by
  have hP := primrec_prod_map (lmS (k := k))
  have hQ := (primrec_prod_map (lmI (k := k))).comp (Primrec.list_reverse (α := Fin k × Bool))
  have mul := primrec_finMatMul (n := 2)
  have h := mul.comp (mul.comp (mul.comp
    (Primrec.const ((wmat [((.x : Gen k), true)] : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 2 → ℤ)) hP)
    (Primrec.const ((wmat [((.x : Gen k), false)] : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 2 → ℤ))) hQ
  refine h.of_eq fun u => ?_
  rw [wmat_commW, wmat_substW, wmat_invW_substW]
  rfl

end Words

/-! ### Affine dependence of `M7` on the data rows -/

section Affine

variable {K R : Type*} [Fintype K] [DecidableEq K] [DecidableEq R]

omit [Fintype K] in
/-- `M7 E p d x y` is affine in `d`. -/
lemma M7_affine (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d d' : R → K → ℤ) (c : ℤ)
    (x y : I7 K R) :
    M7 E p (d + c • d') x y = M7 E p d x y + c * (M7 E p d' x y - M7 E p 0 x y) := by
  rcases x with ((a | g) | (s | r)) | t <;> rcases y with ((a' | g') | (s' | r')) | t' <;>
    simp [M7, M6s, scale_apply] <;> ring

end Affine

section Instance

variable {k : ℕ} (rels : List (WordProblem.Word k))

lemma quiverOf_apply (d : V4 → KT rels → ℤ) (i j : Fin (NT rels)) :
    quiverOf rels d i j = M7 (ET rels) (pT rels) d ((eT rels).symm i) ((eT rels).symm j) := rfl

lemma quiverOf_sum (s : Finset V4) (c : V4 → ℤ) (D : V4 → V4 → KT rels → ℤ) (i j : Fin (NT rels)) :
    quiverOf rels (∑ q ∈ s, c q • D q) i j =
      quiverOf rels 0 i j + ∑ q ∈ s, c q * (quiverOf rels (D q) i j - quiverOf rels 0 i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • D a), quiverOf_apply,
      M7_affine, ← quiverOf_apply, ← quiverOf_apply, ← quiverOf_apply, ih]
    ring

/-- Target rows as a function of the 2×2 matrix `W` (so that `YT rels u = Yof rels (wmat (commW u))`). -/
def Yof (W : Matrix (Fin 2) (Fin 2) ℤ) : V4 → KT rels → ℤ :=
  fun a => fRow (vT rels) (Lam W 1 *ᵥ Pi.single a 1)

lemma YT_eq_Yof (u : WordProblem.Word k) : YT rels u = Yof rels (wmat (commW u)) := rfl

/-- The matrix unit at `q`. -/
def ebasis (q : V4) : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if (i, j) = q then 1 else 0

lemma Lam_add_left (A B C : Matrix (Fin 2) (Fin 2) ℤ) : Lam (A + B) C = Lam A C + Lam B C := by
  funext p q; simp [Lam, add_mul]

lemma Lam_smul_left (c : ℤ) (A C : Matrix (Fin 2) (Fin 2) ℤ) : Lam (c • A) C = c • Lam A C := by
  funext p q; simp [Lam, mul_assoc]

lemma Yof_add (A B : Matrix (Fin 2) (Fin 2) ℤ) : Yof rels (A + B) = Yof rels A + Yof rels B := by
  funext a
  simp only [Yof, Lam_add_left, add_mulVec, fRow_add, Pi.add_apply]

lemma Yof_smul (c : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Yof rels (c • A) = c • Yof rels A := by
  funext a
  simp only [Yof, Lam_smul_left, smul_mulVec, fRow_smul, Pi.smul_apply]

lemma Yof_zero : Yof rels 0 = 0 := by
  simpa using Yof_smul rels 0 0

lemma Yof_sum (s : Finset V4) (c : V4 → ℤ) :
    Yof rels (∑ q ∈ s, c q • ebasis q) = ∑ q ∈ s, c q • Yof rels (ebasis q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Yof_zero rels
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Yof_add, Yof_smul, ih]

lemma eq_sum_ebasis (W : Matrix (Fin 2) (Fin 2) ℤ) : W = ∑ q : V4, W q.1 q.2 • ebasis q := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, ebasis, smul_eq_mul, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  simp [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The constant part of the entries of `quiverOf rels (YT rels u)`. -/
def kappa0 (i j : Fin (NT rels)) : ℤ := quiverOf rels 0 i j

/-- The coefficient of `wmat (commW u) q` in the entries of `quiverOf rels (YT rels u)`. -/
def kappa (i j : Fin (NT rels)) (q : V4) : ℤ :=
  quiverOf rels (Yof rels (ebasis q)) i j - quiverOf rels 0 i j

lemma Yof_eq_sum (W : Matrix (Fin 2) (Fin 2) ℤ) :
    Yof rels W = ∑ q : V4, W q.1 q.2 • Yof rels (ebasis q) := by
  conv_lhs => rw [eq_sum_ebasis W]
  exact Yof_sum rels _ _

/-- **Affine decomposition** of the target quiver in the entries of `wmat (commW u)`. -/
theorem quiverOf_affine (u : WordProblem.Word k) (i j : Fin (NT rels)) :
    quiverOf rels (YT rels u) i j =
      kappa0 rels i j + ∑ q : V4, kappa rels i j q * wmat (commW u) q.1 q.2 := by
  rw [YT_eq_Yof, Yof_eq_sum, quiverOf_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => mul_comm _ _)

attribute [local irreducible] kappa0 kappa quiverOf

/-- **`u ↦ quiverOf rels (YT rels u)` is primrec.** -/
theorem primrec_quiverOf_YT :
    Primrec fun u : WordProblem.Word k => quiverOf rels (YT rels u) := by
  refine primrec_mat_of_entry ?_
  have hW := primrec_wmat_commW (k := k)
  have hk0' : Primrec fun ij : Fin (NT rels) × Fin (NT rels) => kappa0 rels ij.1 ij.2 :=
    Primrec.dom_finite _
  have hk0 : Primrec fun p : (WordProblem.Word k × Fin (NT rels)) × Fin (NT rels) =>
      kappa0 rels p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin (NT rels) × Fin (NT rels)) × V4 => kappa rels z.1.1 z.1.2 z.2 :=
    Primrec.dom_finite _
  -- the inner summand, as a function of `((p, a), b)`
  have hin : Primrec₂ fun (x : ((WordProblem.Word k × Fin (NT rels)) × Fin (NT rels)) × Fin 2)
      (b : Fin 2) => kappa rels x.1.1.2 x.1.2 (x.2, b) * wmat (commW x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (WordProblem.Word k × Fin (NT rels)) × Fin (NT rels)) (a : Fin 2) =>
      ∑ b : Fin 2, kappa rels p.1.2 p.2 (a, b) * wmat (commW p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  rw [quiverOf_affine, Fintype.sum_prod_type]

end Instance

end Tang

/-
Axiom check (`lean/scratch-Q11/Axioms.lean`, 2026-11-29): `primrec_wmat_commW`, `quiverOf_affine`,
`primrec_quiverOf_YT` depend on [propext, Classical.choice, Quot.sound].
-/
