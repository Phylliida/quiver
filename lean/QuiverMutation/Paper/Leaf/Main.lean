import QuiverMutation.Paper.Leaf.Types
import QuiverMutation.Paper.Order.Thm48
import QuiverMutation.BMR.Main

/-!
# Paper Section 7: the leaf reduction (Lemma 7.1, Lemma 7.2, Corollary 7.3)

`docs/dyadic-descent/leaf/LEAF-PROOF.md` §1–§2 (statements and proofs), `LEAN-ROUTE.md` (Lean
route). For a quiver `B` on `n` vertices and a vertex `v`, `leaf B v` is `B̂_v`: `B` with one new
vertex `w` (index `0`; old vertex `j` is `j.succ`) and three arrows `w → v`.

* `lemma_7_1_a`: `B̂_v` mutation-acyclic ⇒ `B` mutation-acyclic (Buan–Marsh–Reiten, full subquiver,
  `BMR.buanMarshReiten`).
* `lemma_7_1_b`: a mutation sequence avoiding `v` that makes `B` acyclic makes `B̂_v` acyclic.
* `lemma_7_1_c`: `S(B̂_v)` is indefinite, and `B̂_v` is connected if `B` is.
* `lemma_7_2`: `B` skew, connected, mutation-acyclic, `S` positive semidefinite ⇒ some `B̂_v` is
  mutation-acyclic; if `S` is positive definite, every `B̂_v` is.
* `cor_7_3`: for `B` skew, connected, `S` psd: `B` mutation-acyclic ⇔ some `B̂_v` mutation-acyclic;
  if `S` is positive definite, `B` mutation-acyclic ⇔ `B̂_v` mutation-acyclic, for every `v`.

Proof of 7.2 (the **leaf-row trick**, LEAF-PROOF §2): write `B` (up to relabelling) as the exchange
matrix of the seed `seedOf B⁰ ks` of an upper labelled acyclic `B⁰` (`exists_acyclic_seed`). The type
input (`Leaf.type_input`): `S` is congruent to `cartan B⁰` (`text_4_congr` with a seed order and its
frame), so `cartan B⁰` is psd (pd if `S` is). Connected psd: Dynkin (`Leaf.good_of_posDef`, every
`a`) or affine (`Leaf.exists_good_of_affine`, some `a`); either way some path to the same exchange
matrix has a row `±e_aᵀ` in its `C`-matrix. The leaf-row lemma (`Leaf.mutateSeq_map_succ_leafExt`)
then mutates the acyclic `B⁰` plus a leaf at `i` into `B` plus a leaf at `a` (`Leaf.leaf_of_good`).
-/

namespace QuiverMutation.Paper

open Matrix

variable {n m : ℕ}

namespace Leaf

/-! ### Assembly: from a good row to a mutation-acyclic leaf quiver -/

/-- If the seed `ks` of the upper labelled `B⁰` has exchange matrix `relabel π B`, and some path to
the same exchange matrix has a row `±e_aᵀ` in its `C`-matrix, then `B̂_{π a}` is mutation-acyclic. -/
theorem leaf_of_good {B0 B : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B) {a : Fin n}
    (hg : Good B0 ks a) : MutationAcyclic (leaf B (π a)) := by
  obtain ⟨ks', hks', i, ε, hε, hrow⟩ := hg
  set r : Vec n := fun j => (1 : Mat n) i j with hr
  have hr0 : ∀ j, 0 ≤ ((3 : ℤ) • r) j := fun j => by
    simp only [hr, Pi.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> norm_num
  have hac : IsAcyclic (leafExt B0 ((3 : ℤ) • r)) := (upperLabelled_leafExt hup hr0).isAcyclic
  have hC : (seedOf B0 ks').C i = fun b => if b = a then ε else 0 := funext hrow
  have hmut : mutateSeq (ks'.map Fin.succ) (leafExt B0 ((3 : ℤ) • r)) =
      leafExt (relabel π B) ((3 : ℤ) • fun b => if b = a then ε else 0) := by
    rw [mutateSeq_map_succ_leafExt ks' hskew, rowMutSeq_smul (by norm_num), hr, ← seedOf_C_row, hC,
      hks', hks]
  have hrel : relabel (extPerm π) (leaf B (π a)) = leaf (relabel π B) a := by
    rw [relabel_leaf, Equiv.symm_apply_apply]
  rcases hε with rfl | rfl
  · refine mutationAcyclic_of_mutateSeq hac (ks'.map Fin.succ) (extPerm π) ?_
    rw [hmut, hrel, leaf]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  · refine mutationAcyclic_of_mutateSeq hac (ks'.map Fin.succ ++ [0]) (extPerm π) ?_
    have hneg : ((3 : ℤ) • fun b : Fin n => if b = a then (-1 : ℤ) else 0) =
        -(fun j => if j = a then (3 : ℤ) else 0) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      split_ifs <;> norm_num
    rw [mutateSeq_append, hmut, hrel, leaf, hneg]
    show mutate 0 (leafExt _ _) = _
    rw [mutate_zero_leafExt _ (fun i j => by
      simp only [Pi.neg_apply]
      split_ifs <;> norm_num), neg_neg]

/-! ### Type input: `S` psd ⇒ the Cartan form of an acyclic seed is psd -/

lemma isUnit_det_toReal {M : Mat n} (h : IsUnit M.det) : IsUnit (toReal M).det := by
  have : (toReal M).det = Int.castRingHom ℝ M.det := by
    rw [RingHom.map_det]; rfl
  rw [this]
  exact h.map _

lemma vR_dotProduct_vR (x y : Vec n) : vR x ⬝ᵥ vR y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [vR, dotProduct]

lemma vR_injective : Function.Injective (vR : Vec n → Fin n → ℝ) := by
  intro x y h
  funext i
  have := congrFun h i
  simpa [vR] using this

/-- If `S = Mᵀ G M` with `M` unimodular, then the integer form of `G` is the real form of `S` at
`M⁻¹x`. -/
lemma bil_eq_quad {S G M : Mat n} (hM : IsUnit (toReal M).det) (hSM : S = Mᵀ * G * M) (x : Vec n) :
    ∃ y : Fin n → ℝ, (y = 0 ↔ x = 0) ∧
      ((bil G x x : ℤ) : ℝ) = y ⬝ᵥ (toReal S *ᵥ y) := by
  refine ⟨(toReal M)⁻¹ *ᵥ vR x, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h2 : toReal M *ᵥ ((toReal M)⁻¹ *ᵥ vR x) = vR x := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec]
    rw [h, mulVec_zero] at h2
    exact vR_injective (by rw [← h2]; funext i; simp [vR])
  · subst h
    have : vR (0 : Vec n) = 0 := by funext i; simp [vR]
    rw [this, mulVec_zero]
  · rw [hSM, quad_congr, mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec, toReal_mulVec,
      vR_dotProduct_vR]
    rfl

/-- **Type input** (LEAF-PROOF §2, proof of 7.2 step 1): a skew, connected, mutation-acyclic `B`
with `S` positive semidefinite is (up to relabelling) the exchange matrix of a seed of a connected
upper labelled `Q₀` whose Cartan form is positive semidefinite, and positive definite if `S` is. -/
theorem type_input {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hma : MutationAcyclic B) (hpsd : (toReal (Smat B)).PosSemidef) :
    ∃ (Q0 : Mat (m + 1)) (ks : List (Fin (m + 1))) (π : Equiv.Perm (Fin (m + 1))),
      IsSkew Q0 ∧ UpperLabelled Q0 ∧ IsConnected Q0 ∧ mutateSeq ks Q0 = relabel π B ∧
      (∀ x, 0 ≤ bil (cartan Q0) x x) ∧
      ((toReal (Smat B)).PosDef → FiniteType.PosDef (cartan Q0)) := by
  obtain ⟨Q0, ks, π, hQs, hQu, hks, hmut⟩ := exists_acyclic_seed hB hma
  obtain ⟨ks', π', he'⟩ := hmut
  have hQc : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn he'
  obtain ⟨σ0, L0, hΛ0, hL0⟩ := seed_order_frame hQs hQu hks
  obtain ⟨⟨P, hPdet, hSP⟩, hGU, -⟩ := text_4_congr hB hconn ((def_4_1 hB σ0).2 hΛ0) hL0
  have hSM : Smat B = (L0 * P)ᵀ * cartan Q0 * (L0 * P) := by
    rw [hSP, hGU, cartan_eq_companion_add hQs hQu, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hL0det : IsUnit L0.det := by
    have h := congrArg Matrix.det hL0.1
    rw [det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri Q0),
      det_eq_one_of_unitri (companionAt_isUnitri B σ0), mul_one] at h
    exact IsUnit.of_mul_eq_one _ h
  have hM : IsUnit (toReal (L0 * P)).det := by
    apply isUnit_det_toReal
    rw [det_mul]
    exact hL0det.mul hPdet
  refine ⟨Q0, ks, π, hQs, hQu, hQc, hks, fun x => ?_, fun hpd x hx => ?_⟩
  · obtain ⟨y, -, hy⟩ := bil_eq_quad hM hSM x
    have := hpsd.dotProduct_mulVec_nonneg y
    rw [star_trivial, ← hy] at this
    exact_mod_cast this
  · obtain ⟨y, hy0, hy⟩ := bil_eq_quad hM hSM x
    have := hpd.dotProduct_mulVec_pos (fun h => hx (hy0.1 h))
    rw [star_trivial, ← hy] at this
    exact_mod_cast this

end Leaf

/-! ### Lemma 7.1 -/

/-- **Lemma 7.1(a) (leaf).** If `B̂_v` is mutation-acyclic, then so is `B`: `B` is the full subquiver
of `B̂_v` on the old vertices ([BMR08, Cor. 5.3], `BMR.buanMarshReiten`). -/
theorem lemma_7_1_a {B : Mat n} (hB : IsSkew B) (v : Fin n) (h : MutationAcyclic (leaf B v)) :
    MutationAcyclic B := by
  have := BMR.buanMarshReiten (leaf B v) (Leaf.isSkew_leafExt hB _) h (Fin.succEmb n)
  convert this using 1

namespace Leaf

/-- Mutations at vertices other than `v` do not change the row of `w` in `B̂_v`. -/
lemma rowMutSeq_leafRow {B : Mat n} {v : Fin n} (ks : List (Fin n)) (hv : v ∉ ks) :
    Leaf.rowMutSeq ks B (fun j => if j = v then 3 else 0) = fun j => if j = v then 3 else 0 := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    have hk : k ≠ v := fun h => hv (h ▸ List.mem_cons_self ..)
    rw [Leaf.rowMutSeq_cons, Leaf.rowMut_of_eq_zero _ (by simp [hk]), ih (fun h => hv (List.mem_cons_of_mem _ h))]

/-- `B̂_v` of an acyclic `B` is acyclic. -/
lemma isAcyclic_leaf {B : Mat n} (h : IsAcyclic B) (v : Fin n) : IsAcyclic (leaf B v) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨Leaf.extPerm σ, ?_⟩
  rw [Leaf.relabel_leaf]
  exact Leaf.upperLabelled_leafExt hσ fun j => by split_ifs <;> norm_num

end Leaf

/-- **Lemma 7.1(b) (leaf).** If a sequence of mutations at vertices other than `v` turns `B` into an
acyclic quiver, then `B̂_v` is mutation-acyclic (the same sequence turns `B̂_v` into that acyclic
quiver plus the leaf `w → v`). -/
theorem lemma_7_1_b {B : Mat n} (hB : IsSkew B) (v : Fin n) (ks : List (Fin n)) (hv : v ∉ ks)
    (hac : IsAcyclic (mutateSeq ks B)) : MutationAcyclic (leaf B v) := by
  refine ⟨ks.map Fin.succ, ?_⟩
  rw [leaf, Leaf.mutateSeq_map_succ_leafExt ks hB, Leaf.rowMutSeq_leafRow ks hv]
  exact Leaf.isAcyclic_leaf hac v

/-- The real form of a matrix on a vector supported on two coordinates. -/
lemma Leaf.quad_two {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {p q : Fin k} (hpq : p ≠ q) (s t : ℝ) :
    (fun i => if i = p then s else if i = q then t else 0) ⬝ᵥ
        (A *ᵥ fun i => if i = p then s else if i = q then t else 0) =
      s * (A p p * s + A p q * t) + t * (A q p * s + A q q * t) := by
  have hrow : ∀ i, (A *ᵥ fun i => if i = p then s else if i = q then t else 0) i =
      A i p * s + A i q * t := by
    intro i
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_eq_add p q hpq (fun x hx => by simp [hx.1, hx.2])]
    simp [Ne.symm hpq]
  simp only [dotProduct, hrow]
  rw [Fintype.sum_eq_add p q hpq (fun x hx => by simp [hx.1, hx.2])]
  simp [Ne.symm hpq]

/-- **Lemma 7.1(c) (leaf).** `S(B̂_v)` is indefinite (its principal `2 × 2` minor on `{v, w}` is
`4 - 9 < 0`), and `B̂_v` is connected if `B` is. -/
theorem lemma_7_1_c {B : Mat n} (hB : IsSkew B) (v : Fin n) :
    Indefinite (Smat (leaf B v)) ∧ (IsConnected B → IsConnected (leaf B v)) := by
  have hsk : IsSkew (leaf B v) := Leaf.isSkew_leafExt hB _
  obtain ⟨-, hsym, hdiag, habs⟩ := text_4_S hsk
  have hpq : (0 : Fin (n + 1)) ≠ v.succ := (Fin.succ_ne_zero v).symm
  set c := Smat (leaf B v) 0 v.succ with hc
  have hc3 : |c| = 3 := by
    rw [hc, habs _ _ hpq]
    simp [leaf]
  have hcs : Smat (leaf B v) v.succ 0 = c := by
    rw [hc]; exact congrFun (congrFun hsym 0) v.succ
  have hT : ∀ i j, toReal (Smat (leaf B v)) i j = (Smat (leaf B v) i j : ℝ) := fun _ _ => rfl
  refine ⟨⟨⟨fun i => if i = 0 then 1 else if i = v.succ then -((c : ℝ) / 3) else 0, ?_⟩,
    ⟨fun i => if i = 0 then 1 else if i = v.succ then 0 else 0, ?_⟩⟩, fun hconn => ?_⟩
  · rw [Leaf.quad_two _ hpq, hT, hT, hT, hT, hdiag, hdiag, hcs]
    have : (c : ℝ) ^ 2 = 9 := by
      have : c ^ 2 = 9 := by rw [← sq_abs, hc3]; norm_num
      exact_mod_cast this
    push_cast
    nlinarith
  · rw [Leaf.quad_two _ hpq, hT, hT, hT, hT, hdiag, hdiag]
    norm_num
  · -- every vertex is joined to `w = 0`
    have hsymm : ∀ a b, Adj (leaf B v) a b → Adj (leaf B v) b a := fun a b h e =>
      h (by have := hsk a b; rw [e] at this; linarith)
    have h0 : ∀ j, Relation.ReflTransGen (Adj (leaf B v)) 0 j := by
      intro j
      induction j using Fin.cases with
      | zero => exact Relation.ReflTransGen.refl
      | succ b =>
        have hw : Adj (leaf B v) 0 v.succ := by simp [Adj, leaf]
        refine Relation.ReflTransGen.head hw ?_
        exact Relation.ReflTransGen.lift Fin.succ (fun a b h => h) (hconn v b)
    have hsymmR : ∀ a b, Relation.ReflTransGen (Adj (leaf B v)) a b →
        Relation.ReflTransGen (Adj (leaf B v)) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
    intro i j
    exact (hsymmR _ _ (h0 i)).trans (h0 j)

/-! ### Lemma 7.2 and Corollary 7.3 -/

/-- **Lemma 7.2 (avoidable vertex), leaf form.** Let `B` (on `n = m + 1` vertices) be skew-symmetric,
connected and mutation-acyclic, with `S = Smat B` positive semidefinite. Then `B̂_v` is
mutation-acyclic for some vertex `v`; if `S` is positive definite, `B̂_v` is mutation-acyclic for
every `v`.

(LEAF-PROOF §1 states 7.2 as "some vertex `v` has the property of 7.1(b)"; the Lean proof is the
leaf-row trick of LEAF-PROOF §2, whose conclusion is the mutation-acyclicity of `B̂_v`, which is what
Corollary 7.3 uses.) -/
theorem lemma_7_2 {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hma : MutationAcyclic B) (hpsd : (toReal (Smat B)).PosSemidef) :
    (∃ v, MutationAcyclic (leaf B v)) ∧
      ((toReal (Smat B)).PosDef → ∀ v, MutationAcyclic (leaf B v)) := by
  obtain ⟨Q0, ks, π, hQs, hQu, hQc, hks, hQpsd, hQpd⟩ := Leaf.type_input hB hconn hma hpsd
  refine ⟨?_, fun hpd v => ?_⟩
  · by_cases hpd : FiniteType.PosDef (cartan Q0)
    · exact ⟨π 0, Leaf.leaf_of_good hQs hQu hks (Leaf.good_of_posDef hQs hQu hpd ks 0)⟩
    · obtain ⟨a, ha⟩ := Leaf.exists_good_of_affine hQs hQu hQc hQpsd hpd ks
      exact ⟨π a, Leaf.leaf_of_good hQs hQu hks ha⟩
  · have := Leaf.leaf_of_good hQs hQu hks (Leaf.good_of_posDef hQs hQu (hQpd hpd) ks (π.symm v))
    rwa [Equiv.apply_symm_apply] at this

/-- **Corollary 7.3.** Let `B` (on `n = m + 1` vertices) be skew-symmetric and connected, with
`S = Smat B` positive semidefinite. Then `B` is mutation-acyclic iff `B̂_v` is mutation-acyclic for
some `v`. If `S` is positive definite, then for every vertex `v` (in particular `v = 1`, the paper's
choice), `B` is mutation-acyclic iff `B̂_v` is. -/
theorem cor_7_3 {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hpsd : (toReal (Smat B)).PosSemidef) :
    (MutationAcyclic B ↔ ∃ v, MutationAcyclic (leaf B v)) ∧
      ((toReal (Smat B)).PosDef → ∀ v, (MutationAcyclic B ↔ MutationAcyclic (leaf B v))) := by
  refine ⟨⟨fun h => (lemma_7_2 hB hconn h hpsd).1, fun ⟨v, hv⟩ => lemma_7_1_a hB v hv⟩,
    fun hpd v => ⟨fun h => (lemma_7_2 hB hconn h hpsd).2 hpd v, lemma_7_1_a hB v⟩⟩

end QuiverMutation.Paper
