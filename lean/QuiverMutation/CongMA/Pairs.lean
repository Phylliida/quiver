import QuiverMutation.CK.Cor1
import QuiverMutation.CK.Full
import QuiverMutation.FNPair.Big
import QuiverMutation.COQ.Congruence
import QuiverMutation.Inv.Subdivision

/-!
# Congruent companions, inequivalent acyclic quivers: the eleven genuine census pairs

The rank-4 census of the earlier project (`src/e15b_gen.py`, `src/e13_congruence.gp`,
`src/e17_congr_general.gp`; outputs `out_e15b_W*.txt`, `out_e17c_W*.txt`; classification
`src/e16_opptype.py`) tested all connected acyclic rank-4 quivers with arrow weights `≤ 5`
(8345 reflection classes) for integral congruence of unipotent companions inside buckets of equal
Alexander polynomial: 96 congruent pairs of distinct reflection classes, 85 of them of *opposite type*
(`Q'` reflection equivalent to the opposite quiver `Q^op`) and 11 *genuine* (neither `Q` nor `Q^op`).
List and provenance: `docs/formalization-survey/congma/PAIRS.md`.

Conventions. A census tuple `(b₁₂, b₁₃, b₁₄, b₂₃, b₂₄, b₃₄)` is the quiver `qv …` with `b_ij` arrows
`i → j` (`i < j`, library convention `b_ij > 0` for arrows `i → j`); the identity is a topological
order. The census matrix `U(a)` (1 on the diagonal, `-b_ij` above) is the library's `companion`
(Fomin–Neville's convention `-B = U - Uᵀ`, [FN, Def 4.2]); the census certificate satisfies
`gᵀ U(a) g = U(b)`, i.e. `COQ.IntCongr` ([FN, Def 4.1], `U' = G U Gᵀ` with `G = gᵀ`).

* `genuine_ok`: the eleven pairs with their certificates pass all checks (`decide`).
* `CPair.Ok.intCongr`: the companions of each pair are integrally congruent.
* `CPair.Ok.not_mutEquiv`: `Q ≁ Q'` and `Q ≁ Q'^op` (Caldero–Keller `CK.mutEquiv_iff_reflEquiv`; sink/source
  reflections preserve the underlying weighted graph `|B|` up to relabelling, `Inv.reflEquiv_abs`, and the
  arrow counts differ).
* `intCongr_of_inBraidOrbit`: the signed braid orbit of a unipotent companion lies in its integral
  congruence class.
* **`congruence_strictly_coarser`** (headline): on mutation-acyclic quivers, integral congruence of
  `Λ`-companions is strictly coarser than the signed braid orbit.

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.
-/

namespace QuiverMutation

namespace CongMA

open Matrix FNPair

variable {n : ℕ}

/-! ### Generalities -/

/-- A unimodular certificate `gᵀ U g = U'` gives integral congruence [FN, Def 4.1]. -/
lemma intCongr_of_cert {U U' g : Mat n} (hg : IsUnit g.det) (h : gᵀ * U * g = U') :
    COQ.IntCongr U U' := by
  obtain ⟨G, hG⟩ := (Matrix.isUnit_iff_isUnit_det gᵀ).2 (by rwa [Matrix.det_transpose])
  exact ⟨G, by rw [hG, Matrix.transpose_transpose, h]⟩

/-- **The signed braid orbit refines integral congruence.** If `U(B', o')` lies in the `B_n^±`-orbit
of `U(B, o)`, the two companions are integrally congruent: the Gram matrix of a sequence `V` is
`(colMat V)ᵀ U (colMat V)`, and `det (colMat V) = ±1` since both companions have determinant `1`. -/
theorem intCongr_of_inBraidOrbit {B B' : Mat n} {o o' : Equiv.Perm (Fin n)}
    (h : CKWild.InBraidOrbit (companionAt B o) (companionAt B' o')) :
    COQ.IntCongr (companionAt B o) (companionAt B' o') := by
  obtain ⟨V, -, hV⟩ := h
  have hc : (colMat V)ᵀ * companion (relabel o B) * colMat V = companion (relabel o' B') := by
    rw [CK.colMat_gram]; exact hV
  exact intCongr_of_cert (isUnit_det_of_congr hc) hc

/-- Reflection-equivalent quivers have the same number of arrows. -/
lemma arrowCount_eq_of_reflEquiv {B B' : Mat n} (hB : IsSkew B) (h : ReflEquiv B B') :
    arrowCount B' = arrowCount B := by
  obtain ⟨π, hπ⟩ := Inv.reflEquiv_abs hB h
  rw [← arrowCount_relabel π B']
  unfold arrowCount
  simp only [relabel_apply, hπ]

/-- **Acyclic quivers with different arrow counts are not mutation equivalent** (Caldero–Keller,
`CK.mutEquiv_iff_reflEquiv`, plus invariance of `|B|` under sink/source reflections). -/
theorem not_mutEquiv_of_arrowCount {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q)
    (ha' : IsAcyclic Q') (hc : arrowCount Q ≠ arrowCount Q') : ¬ MutEquiv Q Q' := fun h =>
  hc (arrowCount_eq_of_reflEquiv hQ ((CK.mutEquiv_iff_reflEquiv hQ ha ha').1 h)).symm

/-- The opposite of an upper labelled quiver is acyclic (reverse the order). -/
lemma isAcyclic_neg_of_upper {B : Mat n} (hB : IsSkew B) (hup : UpperLabelled B) :
    IsAcyclic (-B) := by
  refine ⟨Fin.revPerm, fun i j hij => ?_⟩
  simp only [relabel_apply, Matrix.neg_apply, Fin.revPerm_apply]
  have h1 := hup (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.2 hij)
  have h2 := hB (Fin.rev j) (Fin.rev i)
  linarith

lemma isAcyclic_of_upper {B : Mat n} (hup : UpperLabelled B) : IsAcyclic B :=
  ⟨1, by rwa [relabel_one]⟩

lemma mutationAcyclic_of_isAcyclic {B : Mat n} (h : IsAcyclic B) : MutationAcyclic B :=
  ⟨[], h⟩

/-- Under the identity order, `U(B, 1) = companion B`. -/
lemma companionAt_one (B : Mat n) : companionAt B 1 = companion B := by
  rw [companionAt, relabel_one]

/-- All `Λ`-companions of a mutation-acyclic quiver are integrally congruent (they lie in one signed
braid orbit, `CK.braidOrbit_of_mutEquiv`). -/
lemma intCongr_lambda {Q : Mat n} (hQ : IsSkew Q) (hma : MutationAcyclic Q)
    {o o' : Equiv.Perm (Fin n)} (ho : InLambda Q o) (ho' : InLambda Q o') :
    COQ.IntCongr (companionAt Q o) (companionAt Q o') :=
  intCongr_of_inBraidOrbit
    (CK.braidOrbit_of_mutEquiv hQ hma ho ho' ⟨[], 1, by rw [mutateSeq_nil, relabel_one]⟩)

/-! ### The census pairs -/

/-- The rank-4 quiver of a census tuple `(b₁₂, b₁₃, b₁₄, b₂₃, b₂₄, b₃₄)`: `b_ij` arrows `i → j`
(`i < j`, vertices `0, 1, 2, 3`). -/
def qv (a b c d e f : ℤ) : Mat 4 := !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

/-- A census pair `(Q, Q')` with its congruence certificate `g`. -/
structure CPair where
  /-- the first quiver `Q` -/
  a : Mat 4
  /-- the second quiver `Q'` -/
  b : Mat 4
  /-- the certificate: `gᵀ U(Q) g = U(Q')` -/
  g : Mat 4

/-- The checks for a census pair: both quivers skew and upper labelled (so the identity is a
topological order), `gᵀ U(Q) g = U(Q')`, and different arrow counts. -/
def CPair.Ok (p : CPair) : Prop :=
  IsSkew p.a ∧ IsSkew p.b ∧ UpperLabelled p.a ∧ UpperLabelled p.b ∧
    m4 (m4 p.gᵀ (companion p.a)) p.g = companion p.b ∧ arrowCount p.a ≠ arrowCount p.b

instance (p : CPair) : Decidable p.Ok := by unfold CPair.Ok; infer_instance

/-- **The eleven genuine census pairs** (`out_e15b_W5.txt`, classified by `src/e16_opptype.py`),
with the census certificates `g` (`gᵀ U(Q) g = U(Q')`). -/
def genuine : List CPair := [
  -- out_e15b_W5.txt line 145, f = x^4 + 55*x^3 + 113*x^2 + 55*x + 1
  ⟨qv 0 0 3 5 0 5, qv 0 0 3 5 1 3,
    !![19, -12, 54, -15; -12, 9, -36, 10; -6, 4, -17, 5; 15, -10, 45, -11]⟩,
  -- out_e15b_W5.txt line 146, f = x^4 + 55*x^3 + 113*x^2 + 55*x + 1
  ⟨qv 0 0 3 5 0 5, qv 0 0 3 5 3 1,
    !![982, -378, 1419, -774; -678, 261, -979, 535; -321, 123, -461, 255; 774, -301, 1133, -600]⟩,
  -- out_e15b_W5.txt line 199, f = x^4 + 62*x^3 + 274*x^2 + 62*x + 1
  ⟨qv 0 0 4 5 0 5, qv 0 0 4 5 1 3,
    !![-89, 114, -528, 126; 66, -32, 241, -60; 48, -49, 249, -60; -126, 156, -732, 175]⟩,
  -- out_e15b_W5.txt line 200, f = x^4 + 62*x^3 + 274*x^2 + 62*x + 1
  ⟨qv 0 0 4 5 0 5, qv 0 0 4 5 3 1,
    !![415, -150, 240, -126; -786, 284, -453, 240; -192, 69, -109, 60; 126, -48, 84, -29]⟩,
  -- out_e15b_W5.txt line 203, f = x^4 + 63*x^3 + 97*x^2 + 63*x + 1
  ⟨qv 0 1 4 5 5 0, qv 0 1 4 4 1 3,
    !![-2, 2, -5, 1; 1, -1, 2, -1; 2, -1, 1, -3; -1, 2, -6, -2]⟩,
  -- out_e15b_W5.txt line 211, f = x^4 + 65*x^3 + 157*x^2 + 65*x + 1
  ⟨qv 0 3 4 5 1 1, qv 1 0 3 5 0 2,
    !![-372972, 531340, -550595, 214134; 451024, -642534, 665820, -258945;
      192999, -274950, 284919, -110803; -285276, 406405, -421125, 163790]⟩,
  -- out_e15b_W5.txt line 212, f = x^4 + 65*x^3 + 157*x^2 + 65*x + 1
  ⟨qv 0 3 4 5 1 1, qv 1 0 5 3 0 2,
    !![-4, 12, -9, 2; 8, -14, 12, -3; 3, -6, 5, -1; -4, 9, -7, 2]⟩,
  -- out_e15b_W5.txt line 213, f = x^4 + 65*x^3 + 157*x^2 + 65*x + 1
  ⟨qv 0 1 5 4 3 1, qv 1 0 3 5 0 2,
    !![4, -7, 15, -6; -3, 6, -12, 5; -5, 9, -18, 8; 3, -6, 14, -4]⟩,
  -- out_e15b_W5.txt line 214, f = x^4 + 65*x^3 + 157*x^2 + 65*x + 1
  ⟨qv 0 1 5 4 3 1, qv 1 0 5 3 0 2,
    !![-8328, 18504, -14972, 3543; 8268, -18371, 14865, -3516; 5879, -13064, 10572, -2497;
      -3688, 8191, -6624, 1578]⟩,
  -- out_e15b_W5.txt line 216, f = x^4 + 66*x^3 + 155*x^2 + 66*x + 1
  ⟨qv 0 2 5 5 4 0, qv 1 2 4 4 0 1,
    !![-3, 7, -10, 6; 2, -6, 8, -5; 4, -10, 13, -9; -3, 8, -12, 6]⟩,
  -- out_e15b_W5.txt line 217, f = x^4 + 66*x^3 + 155*x^2 + 66*x + 1
  ⟨qv 0 2 5 5 4 0, qv 1 0 4 4 2 1,
    !![-24, 49, -64, 28; 24, -36, 53, -24; 36, -64, 88, -39; -29, 53, -72, 32]⟩]

lemma genuine_length : genuine.length = 11 := rfl

/-- All eleven certificates check (kernel `decide`). -/
theorem genuine_ok : ∀ p ∈ genuine, p.Ok := by decide

/-! ### Consequences for a checked pair -/

namespace CPair.Ok

variable {p : CPair} (h : p.Ok)
include h

/-- The certificate is unimodular and `gᵀ U(Q) g = U(Q')`. -/
theorem cert : p.gᵀ * companion p.a * p.g = companion p.b ∧ IsUnit p.g.det := by
  have hc : p.gᵀ * companion p.a * p.g = companion p.b := by
    rw [← m4_eq, ← m4_eq]; exact h.2.2.2.2.1
  exact ⟨hc, isUnit_det_of_congr hc⟩

/-- (a) The unipotent companions (identity = topological order) are integrally congruent. -/
theorem intCongr : COQ.IntCongr (companion p.a) (companion p.b) :=
  intCongr_of_cert h.cert.2 h.cert.1

theorem isAcyclic_a : IsAcyclic p.a := isAcyclic_of_upper h.2.2.1
theorem isAcyclic_b : IsAcyclic p.b := isAcyclic_of_upper h.2.2.2.1

/-- (b) `Q` is mutation equivalent neither to `Q'` nor to the opposite quiver `Q'^op = -Q'`
(the pair is *genuine*). -/
theorem not_mutEquiv : ¬ MutEquiv p.a p.b ∧ ¬ MutEquiv p.a (-p.b) :=
  ⟨not_mutEquiv_of_arrowCount h.1 h.isAcyclic_a h.isAcyclic_b h.2.2.2.2.2,
    not_mutEquiv_of_arrowCount h.1 h.isAcyclic_a (isAcyclic_neg_of_upper h.2.1 h.2.2.2.1)
      (by rw [arrowCount_neg]; exact h.2.2.2.2.2)⟩

/-- For every pair of `Λ`-orders, the companions are integrally congruent but not in one signed braid
orbit. -/
theorem strict {o o' : Equiv.Perm (Fin 4)} (ho : InLambda p.a o) (ho' : InLambda p.b o') :
    COQ.IntCongr (companionAt p.a o) (companionAt p.b o') ∧
      ¬ CKWild.InBraidOrbit (companionAt p.a o) (companionAt p.b o') := by
  have hma := mutationAcyclic_of_isAcyclic h.isAcyclic_a
  have hma' := mutationAcyclic_of_isAcyclic h.isAcyclic_b
  have h1 : InLambda p.a 1 := CKFin.inLambda_of_upper h.1 (by rw [relabel_one]; exact h.2.2.1)
  have h1' : InLambda p.b 1 := CKFin.inLambda_of_upper h.2.1 (by rw [relabel_one]; exact h.2.2.2.1)
  refine ⟨?_, fun hb => h.not_mutEquiv.1 ((CK.braidOrbit_iff_mutEquiv h.1 h.2.1 hma hma' ho ho').1 hb)⟩
  have c0 : COQ.IntCongr (companionAt p.a 1) (companionAt p.b 1) := by
    rw [companionAt_one, companionAt_one]; exact h.intCongr
  exact ((intCongr_lambda h.1 hma h1 ho).symm.trans c0).trans (intCongr_lambda h.2.1 hma' h1' ho')

end CPair.Ok

/-- **The eleven genuine census pairs.** For each `(Q, Q')` in `genuine`: both are acyclic
(upper labelled), their unipotent companions are integrally congruent, `Q` is mutation equivalent
neither to `Q'` nor to `Q'^op`, and for all orders `o ∈ Λ(Q)`, `o' ∈ Λ(Q')` the companions
`U(Q, o)`, `U(Q', o')` are integrally congruent but not in one signed braid orbit. -/
theorem genuine_pairs : genuine.length = 11 ∧ ∀ p ∈ genuine,
    IsSkew p.a ∧ IsSkew p.b ∧ IsAcyclic p.a ∧ IsAcyclic p.b ∧
      COQ.IntCongr (companion p.a) (companion p.b) ∧
      ¬ MutEquiv p.a p.b ∧ ¬ MutEquiv p.a (-p.b) ∧
      ∀ o o' : Equiv.Perm (Fin 4), InLambda p.a o → InLambda p.b o' →
        COQ.IntCongr (companionAt p.a o) (companionAt p.b o') ∧
          ¬ CKWild.InBraidOrbit (companionAt p.a o) (companionAt p.b o') := by
  refine ⟨rfl, fun p hp => ?_⟩
  have h := genuine_ok p hp
  exact ⟨h.1, h.2.1, h.isAcyclic_a, h.isAcyclic_b, h.intCongr, h.not_mutEquiv.1, h.not_mutEquiv.2,
    fun _ _ ho ho' => h.strict ho ho'⟩

/-! ### The headline -/

/-- The smallest certificate: `Q = (0,1,4,5,5,0)` and `Q' = (0,1,4,4,1,3)` (census line 203). -/
def smallPair : CPair :=
  ⟨qv 0 1 4 5 5 0, qv 0 1 4 4 1 3, !![-2, 2, -5, 1; 1, -1, 2, -1; 2, -1, 1, -3; -1, 2, -6, -2]⟩

lemma smallPair_mem : smallPair ∈ genuine :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- **On mutation-acyclic quivers, integral congruence of `Λ`-companions is strictly coarser than the
signed braid orbit.**

1. (coarser) For any quivers `B`, `B'` and linear orders `o`, `o'`: if `U(B', o')` lies in the signed
   braid orbit `B_n^± · U(B, o)` ([FN, Defs `def:Bn-action`, `def:signed-braid-group`]), then
   `U(B, o)` and `U(B', o')` are integrally congruent ([FN, Def 4.1]).
2. (strictly) There are skew-symmetric acyclic (hence mutation-acyclic) rank-4 quivers `Q`, `Q'` with
   `Λ(Q)`, `Λ(Q')` nonempty (they contain the identity) such that for **all** `o ∈ Λ(Q)`,
   `o' ∈ Λ(Q')` the companions `U(Q, o)`, `U(Q', o')` are integrally congruent but do not lie in one
   signed braid orbit. (Example: `smallPair`, `Q = (0,1,4,5,5,0)`, `Q' = (0,1,4,4,1,3)`; ten more
   in `genuine_pairs`.) -/
theorem congruence_strictly_coarser :
    (∀ (n : ℕ) (B B' : Mat n) (o o' : Equiv.Perm (Fin n)),
      CKWild.InBraidOrbit (companionAt B o) (companionAt B' o') →
        COQ.IntCongr (companionAt B o) (companionAt B' o')) ∧
    ∃ Q Q' : Mat 4, IsSkew Q ∧ IsSkew Q' ∧ IsAcyclic Q ∧ IsAcyclic Q' ∧
      InLambda Q 1 ∧ InLambda Q' 1 ∧
      ∀ o o' : Equiv.Perm (Fin 4), InLambda Q o → InLambda Q' o' →
        COQ.IntCongr (companionAt Q o) (companionAt Q' o') ∧
          ¬ CKWild.InBraidOrbit (companionAt Q o) (companionAt Q' o') := by
  refine ⟨fun _ _ _ _ _ h => intCongr_of_inBraidOrbit h, ?_⟩
  have h := genuine_ok _ smallPair_mem
  exact ⟨smallPair.a, smallPair.b, h.1, h.2.1, h.isAcyclic_a, h.isAcyclic_b,
    CKFin.inLambda_of_upper h.1 (by rw [relabel_one]; exact h.2.2.1),
    CKFin.inLambda_of_upper h.2.1 (by rw [relabel_one]; exact h.2.2.2.1),
    fun _ _ ho ho' => h.strict ho ho'⟩

end CongMA

end QuiverMutation
