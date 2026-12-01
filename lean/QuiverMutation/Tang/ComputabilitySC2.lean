import QuiverMutation.Tang.InstanceSC2
import QuiverMutation.Tang.Computability

/-!
# Computability of the stage-2 self-cancelling target quivers

The analogue of `Tang/Computability.lean` / `Tang/ComputabilityS.lean` for `Tang/InstanceSC2.lean`, for any
letter representation `ρ` and the trim-T1 words (`substWP`, `commWP`):

* `primrec_wmatP_commWP`: `u ↦ ρ.wmat (commWP u)` is primrec (two constant letters and two folds);
* `quiverOfSC2m_affine`: the entries of `quiverOfSC2m v d` are affine in `d`;
* **`primrec_quiverOfSC2_YTP`**: `u ↦ quiverOfSC2 ρ rels (YTP ρ rels u)` is primrec.
-/

namespace Tang

open QuiverMutation Matrix

variable {k : ℕ} (ρ : LetterRep k)

/-! ### The matrix of `commWP u` -/

/-- The word of a signed letter under the T1 substitution. -/
def letP (p : Fin (k + 1) × Bool) : GWord k :=
  if p.2 then substLetterP p.1 else invW (substLetterP p.1)

/-- Its matrix. -/
def lmSP (p : Fin (k + 1) × Bool) : Matrix (Fin 2) (Fin 2) ℤ := ρ.wmat (letP p)

/-- The matrix of its inverse word. -/
def lmIP (p : Fin (k + 1) × Bool) : Matrix (Fin 2) (Fin 2) ℤ := ρ.wmat (invW (letP p))

lemma substWP_eq (u : WordProblem.Word (k + 1)) : substWP u = u.flatMap letP := rfl

lemma wmat_flatMap (f : Fin (k + 1) × Bool → GWord k) (u : WordProblem.Word (k + 1)) :
    ρ.wmat (u.flatMap f) = (u.map fun p => ρ.wmat (f p)).prod := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [List.flatMap_cons, ρ.wmat_append, ih, List.map_cons, List.prod_cons]

lemma invW_flatMap (f : Fin (k + 1) × Bool → GWord k) (u : WordProblem.Word (k + 1)) :
    invW (u.flatMap f) = u.reverse.flatMap fun p => invW (f p) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [List.flatMap_cons, invW_append, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton]

lemma wmatP_commWP (u : WordProblem.Word (k + 1)) :
    ρ.wmat (commWP u) = ρ.wmat [((.x : Gen k), true)] * (u.map (lmSP ρ)).prod *
      ρ.wmat [((.x : Gen k), false)] * (u.reverse.map (lmIP ρ)).prod := by
  rw [commWP, ρ.wmat_append, ρ.wmat_append, ρ.wmat_append, substWP_eq, wmat_flatMap, invW_flatMap,
    wmat_flatMap]
  rfl

theorem primrec_wmatP_commWP :
    Primrec fun u : WordProblem.Word (k + 1) => (ρ.wmat (commWP u) : Fin 2 → Fin 2 → ℤ) := by
  have hP := primrec_prod_map (lmSP ρ)
  have hQ := (primrec_prod_map (lmIP ρ)).comp (Primrec.list_reverse (α := Fin (k + 1) × Bool))
  have mul := primrec_finMatMul (n := 2)
  have h := mul.comp (mul.comp (mul.comp
    (Primrec.const ((ρ.wmat [((.x : Gen k), true)] : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → Fin 2 → ℤ)) hP)
    (Primrec.const ((ρ.wmat [((.x : Gen k), false)] : Matrix (Fin 2) (Fin 2) ℤ) :
      Fin 2 → Fin 2 → ℤ))) hQ
  refine h.of_eq fun u => ?_
  rw [wmatP_commWP]
  rfl

/-! ### Affine dependence on the data rows -/

section Affine

variable {m : ℕ} (v : Fin m → V4 → ℤ)

lemma MSC2_affine (d d' : V4 → Fin m × Bool → ℤ) (c : ℤ) (x y : ISC2 m) :
    MSC (EmatQ v) (noMark m) (d + c • d') FSC2 x y =
      MSC (EmatQ v) (noMark m) d FSC2 x y +
        c * (MSC (EmatQ v) (noMark m) d' FSC2 x y - MSC (EmatQ v) (noMark m) 0 FSC2 x y) := by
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

lemma quiverOfSC2m_apply (d : V4 → Fin m × Bool → ℤ) (i j : Fin (NSC2of m)) :
    quiverOfSC2m v d i j = scale (lamG (p2 m)) (MSC (EmatQ v) (noMark m) d FSC2)
      ((eSC2g m).symm i) ((eSC2g m).symm j) := rfl

lemma quiverOfSC2m_sum (s : Finset V4) (c : V4 → ℤ) (D : V4 → V4 → Fin m × Bool → ℤ)
    (i j : Fin (NSC2of m)) :
    quiverOfSC2m v (∑ q ∈ s, c q • D q) i j =
      quiverOfSC2m v 0 i j + ∑ q ∈ s, c q * (quiverOfSC2m v (D q) i j - quiverOfSC2m v 0 i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • D a)]
    simp only [quiverOfSC2m_apply, scale_apply] at ih ⊢
    rw [MSC2_affine, mul_add, ih]
    ring

/-- Target rows as a function of a 2×2 matrix `W`. -/
def YofP (W : Matrix (Fin 2) (Fin 2) ℤ) : V4 → Fin m × Bool → ℤ :=
  fun a => fRow v (Lam W 1 *ᵥ Pi.single a 1)

lemma YofP_add (A B : Matrix (Fin 2) (Fin 2) ℤ) : YofP v (A + B) = YofP v A + YofP v B := by
  funext a
  simp only [YofP, Lam_add_left, add_mulVec, fRow_add, Pi.add_apply]

lemma YofP_smul (c : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : YofP v (c • A) = c • YofP v A := by
  funext a
  simp only [YofP, Lam_smul_left, smul_mulVec, fRow_smul, Pi.smul_apply]

lemma YofP_zero : YofP v 0 = 0 := by
  simpa using YofP_smul v 0 0

lemma YofP_eq_sum (W : Matrix (Fin 2) (Fin 2) ℤ) :
    YofP v W = ∑ q : V4, W q.1 q.2 • YofP v (ebasis q) := by
  classical
  conv_lhs => rw [eq_sum_ebasis W]
  induction (Finset.univ : Finset V4) using Finset.induction_on with
  | empty => simpa using YofP_zero v
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, YofP_add, YofP_smul, ih]

/-- The constant part of the entries. -/
def kappaSC0 (i j : Fin (NSC2of m)) : ℤ := quiverOfSC2m v 0 i j

/-- The coefficient of `W q` in the entries. -/
def kappaSC (i j : Fin (NSC2of m)) (q : V4) : ℤ :=
  quiverOfSC2m v (YofP v (ebasis q)) i j - quiverOfSC2m v 0 i j

theorem quiverOfSC2m_affine (W : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin (NSC2of m)) :
    quiverOfSC2m v (YofP v W) i j = kappaSC0 v i j + ∑ q : V4, kappaSC v i j q * W q.1 q.2 := by
  rw [YofP_eq_sum, quiverOfSC2m_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => mul_comm _ _)

end Affine

/-! ### The target quivers are primrec -/

variable (rels : List (WordProblem.Word (k + 1)))

lemma YTP_eq_YofP (u : WordProblem.Word (k + 1)) :
    YTP ρ rels u = YofP (ρ.vTP rels) (ρ.wmat (commWP u)) := rfl

attribute [local irreducible] kappaSC0 kappaSC quiverOfSC2m

/-- **`u ↦ quiverOfSC2 ρ rels (YTP ρ rels u)` is primrec.** -/
theorem primrec_quiverOfSC2_YTP :
    Primrec fun u : WordProblem.Word (k + 1) => quiverOfSC2 ρ rels (YTP ρ rels u) := by
  refine primrec_mat_of_entry ?_
  set v := ρ.vTP rels
  have hW := primrec_wmatP_commWP ρ
  have hk0' : Primrec fun ij : Fin (NSC2 rels) × Fin (NSC2 rels) => kappaSC0 v ij.1 ij.2 :=
    Primrec.dom_finite _
  have hk0 : Primrec fun p : (WordProblem.Word (k + 1) × Fin (NSC2 rels)) × Fin (NSC2 rels) =>
      kappaSC0 v p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin (NSC2 rels) × Fin (NSC2 rels)) × V4 => kappaSC v z.1.1 z.1.2 z.2 :=
    Primrec.dom_finite _
  have hin : Primrec₂ fun (x : ((WordProblem.Word (k + 1) × Fin (NSC2 rels)) × Fin (NSC2 rels)) × Fin 2)
      (b : Fin 2) => kappaSC v x.1.1.2 x.1.2 (x.2, b) * ρ.wmat (commWP x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (WordProblem.Word (k + 1) × Fin (NSC2 rels)) × Fin (NSC2 rels))
      (a : Fin 2) => ∑ b : Fin 2, kappaSC v p.1.2 p.2 (a, b) * ρ.wmat (commWP p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  show _ = quiverOfSC2m v (YofP v (ρ.wmat (commWP p.1.1))) p.1.2 p.2
  rw [quiverOfSC2m_affine, Fintype.sum_prod_type]

end Tang
