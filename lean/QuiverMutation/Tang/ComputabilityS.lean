import QuiverMutation.Tang.InstanceS
import QuiverMutation.Tang.Computability

/-!
# Computability of the slim instance quivers (size reduction, milestone S-A7, part 1)

`docs/size-reduction/BLUEPRINT-S.md`, §5.2 (S-A7). The approach of `Tang/Computability.lean`: the
entries of `quiverOfS rels (YT rels u)` are affine in the four entries of `wmat (commW u)`, with
constant coefficients, and `u ↦ wmat (commW u)` is primrec (`primrec_wmat_commW`).

* `embS7 S : I7S K R P ↪ I7 K R` and `M7S_eq_M7_emb`: the slim final matrix is the principal
  submatrix of `M7` on the image of `embS7` (for any slim gadget set);
* `M7S_affine` (from the committed `M7_affine`), `quiverOfS_affine`;
* **`primrec_quiverOfS_YT`**: `u ↦ quiverOfS rels (YT rels u)` is primrec.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### The slim final matrix inside `M7` -/

section Emb

variable {K R P : Type*}

/-- The slim final indices inside the full ones. -/
def embS7 (S : SlimData K R P) : I7S K R P ↪ I7 K R :=
  (embS S).sumMap (Function.Embedding.refl _)

variable [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R] [DecidableEq P]

omit [Fintype K] [Fintype R] in
/-- The slim final matrix is the principal submatrix of `M7` on the image of `embS7`. -/
theorem M7S_eq_M7_emb (S : SlimData K R P) (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d : R → K → ℤ)
    (x y : I7S K R P) : M7S S E p d x y = M7 E p d (embS7 S x) (embS7 S y) := by
  rw [M7_eq_M7G]
  rcases x with (x | f) | t <;> rcases y with (y | f') | t' <;> rfl

omit [Fintype K] [Fintype R] in
/-- `M7S S E p d x y` is affine in `d`. -/
lemma M7S_affine (S : SlimData K R P) (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d d' : R → K → ℤ)
    (c : ℤ) (x y : I7S K R P) :
    M7S S E p (d + c • d') x y = M7S S E p d x y + c * (M7S S E p d' x y - M7S S E p 0 x y) := by
  simp only [M7S_eq_M7_emb]
  exact M7_affine E p d d' c _ _

end Emb

/-! ### The slim instance -/

section Instance

variable {k : ℕ} (rels : List (WordProblem.Word k))

lemma quiverOfS_apply (d : V4 → KT rels → ℤ) (i j : Fin (NTS rels)) :
    quiverOfS rels d i j =
      M7S (slimT rels) (ET rels) (pT rels) d ((eTS rels).symm i) ((eTS rels).symm j) := rfl

lemma quiverOfS_sum (s : Finset V4) (c : V4 → ℤ) (D : V4 → V4 → KT rels → ℤ)
    (i j : Fin (NTS rels)) :
    quiverOfS rels (∑ q ∈ s, c q • D q) i j =
      quiverOfS rels 0 i j + ∑ q ∈ s, c q * (quiverOfS rels (D q) i j - quiverOfS rels 0 i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • D a), quiverOfS_apply,
      M7S_affine, ← quiverOfS_apply, ← quiverOfS_apply, ← quiverOfS_apply, ih]
    ring

/-- The constant part of the entries of `quiverOfS rels (YT rels u)`. -/
def kappaS0 (i j : Fin (NTS rels)) : ℤ := quiverOfS rels 0 i j

/-- The coefficient of `wmat (commW u) q` in the entries of `quiverOfS rels (YT rels u)`. -/
def kappaS (i j : Fin (NTS rels)) (q : V4) : ℤ :=
  quiverOfS rels (Yof rels (ebasis q)) i j - quiverOfS rels 0 i j

/-- **Affine decomposition** of the slim target quiver in the entries of `wmat (commW u)`. -/
theorem quiverOfS_affine (u : WordProblem.Word k) (i j : Fin (NTS rels)) :
    quiverOfS rels (YT rels u) i j =
      kappaS0 rels i j + ∑ q : V4, kappaS rels i j q * wmat (commW u) q.1 q.2 := by
  rw [YT_eq_Yof, Yof_eq_sum, quiverOfS_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => mul_comm _ _)

attribute [local irreducible] kappaS0 kappaS quiverOfS

/-- **`u ↦ quiverOfS rels (YT rels u)` is primrec.** -/
theorem primrec_quiverOfS_YT :
    Primrec fun u : WordProblem.Word k => quiverOfS rels (YT rels u) := by
  refine primrec_mat_of_entry ?_
  have hW := primrec_wmat_commW (k := k)
  have hk0' : Primrec fun ij : Fin (NTS rels) × Fin (NTS rels) => kappaS0 rels ij.1 ij.2 :=
    Primrec.dom_finite _
  have hk0 : Primrec fun p : (WordProblem.Word k × Fin (NTS rels)) × Fin (NTS rels) =>
      kappaS0 rels p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin (NTS rels) × Fin (NTS rels)) × V4 =>
      kappaS rels z.1.1 z.1.2 z.2 :=
    Primrec.dom_finite _
  -- the inner summand, as a function of `((p, a), b)`
  have hin : Primrec₂ fun (x : ((WordProblem.Word k × Fin (NTS rels)) × Fin (NTS rels)) × Fin 2)
      (b : Fin 2) => kappaS rels x.1.1.2 x.1.2 (x.2, b) * wmat (commW x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (WordProblem.Word k × Fin (NTS rels)) × Fin (NTS rels))
      (a : Fin 2) => ∑ b : Fin 2, kappaS rels p.1.2 p.2 (a, b) * wmat (commW p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  rw [quiverOfS_affine, Fintype.sum_prod_type]

end Instance

end Tang

/-
Axiom check (`lean/scratch-SA/AxiomsA7.lean`, 2026-11-30): `quiverOfS_affine`,
`primrec_quiverOfS_YT` depend on [propext, Classical.choice, Quot.sound]; `M7S_eq_M7_emb` on
[propext, Quot.sound].
-/
