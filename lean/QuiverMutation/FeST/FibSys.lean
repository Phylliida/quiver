import QuiverMutation.FeST.Local

/-!
# Fibre systems: an equivalent description of block decompositions (SURF3, FeST part (3b))

A *fibre system* on `V` is a finite family of "triangles" `j`, each with three fibres `F j 0, F j 1, F j 2 ⊆ V`
(at most two elements each, pairwise disjoint), such that a vertex lying in fibres of two different triangles
lies in a one-element fibre of each, and no vertex lies in fibres of three different triangles.  Its matrix is
`Σ_j T(F j 0, F j 1, F j 2)` (cyclic tripartite matrices).

* `FibSys.decomposable`: the matrix of a fibre system is block-decomposable (each triangle by the table of
  `Local.lean`).
* `FibSys.ofDecomp`: every block decomposition is a fibre system (each block is a cyclic tripartite matrix of its
  local fibres; outlets are exactly the vertices in one-element fibres).
* `FibSys.comap`: fibre systems restrict to full subquivers.
* **`Decomposable.submatrix`**: full subquivers of block-decomposable quivers are block-decomposable
  ([FeST, Remark 4.2]).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

variable {V : Type} [DecidableEq V]

/-- Indicator as an integer. -/
def ind01 (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- A fibre system. -/
structure FibSys (V : Type) [DecidableEq V] where
  J : Type
  [fJ : Fintype J]
  F : J → Fin 3 → Finset V
  card_le : ∀ j i, (F j i).card ≤ 2
  disj : ∀ j i i', i ≠ i' → Disjoint (F j i) (F j i')
  single : ∀ j j' i i' v, j ≠ j' → v ∈ F j i → v ∈ F j' i' → (F j i).card = 1
  three : ∀ j1 j2 j3 i1 i2 i3 v, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 → v ∈ F j1 i1 → v ∈ F j2 i2 → v ∈ F j3 i3 → False

attribute [instance] FibSys.fJ

namespace FibSys

variable (S : FibSys V)

/-- The matrix of a fibre system. -/
def mat : Matrix V V ℤ := fun v w => ∑ j, ∑ i : Fin 3,
  (ind01 (v ∈ S.F j i) * ind01 (w ∈ S.F j (i + 1)) - ind01 (w ∈ S.F j i) * ind01 (v ∈ S.F j (i + 1)))

/-! ### The matrix of a fibre system is decomposable -/

/-- The size pattern of a triangle. -/
def pat (j : S.J) : Pat := fun i => ⟨(S.F j i).card, by have := S.card_le j i; omega⟩

/-- Enumeration of the fibres. -/
noncomputable def enum (v0 : V) (j : S.J) (w : LW) : V :=
  if h : w.2.1 < (S.F j w.1).card then ((S.F j w.1).equivFin.symm ⟨w.2.1, h⟩).1 else v0

lemma used_pat_iff (j : S.J) (w : LW) : used (S.pat j) w = true ↔ w.2.1 < (S.F j w.1).card := by
  simp [used, pat]

lemma enum_mem (v0 : V) (j : S.J) {w : LW} (hw : used (S.pat j) w = true) : S.enum v0 j w ∈ S.F j w.1 := by
  rw [used_pat_iff] at hw
  unfold enum; rw [dif_pos hw]; exact Finset.coe_mem _

lemma enum_inj (v0 : V) (j : S.J) (w w' : LW) (hw : used (S.pat j) w = true)
    (hw' : used (S.pat j) w' = true) (h : S.enum v0 j w = S.enum v0 j w') : w = w' := by
  have m1 := S.enum_mem v0 j hw
  have m2 := S.enum_mem v0 j hw'
  rw [h] at m1
  by_cases hi : w.1 = w'.1
  · rw [used_pat_iff] at hw hw'
    obtain ⟨i, a⟩ := w; obtain ⟨i', a'⟩ := w'
    simp only at hi; subst hi
    unfold enum at h
    simp only at hw hw' h
    rw [dif_pos hw, dif_pos hw'] at h
    have := (S.F j i).equivFin.symm.injective (Subtype.ext h)
    simp only [Fin.mk.injEq] at this
    exact Prod.ext rfl (Fin.ext this)
  · exact absurd m2 (Finset.disjoint_left.1 (S.disj j _ _ hi) m1)

lemma fcnt_eq (v0 : V) (j : S.J) (i : Fin 3) (v : V) :
    fcnt (S.pat j) (S.enum v0 j) i v = ind01 (v ∈ S.F j i) := by
  unfold fcnt ind ind01
  split_ifs with hv
  · set k := (S.F j i).equivFin ⟨v, hv⟩ with hk
    have hk2 : k.1 < 2 := lt_of_lt_of_le k.2 (S.card_le j i)
    have hx0 : used (S.pat j) (i, ⟨k.1, hk2⟩) = true := by rw [used_pat_iff]; exact k.2
    have hg0 : S.enum v0 j (i, ⟨k.1, hk2⟩) = v := by
      unfold enum; simp only
      rw [dif_pos k.2]
      simp [hk]
    rw [Finset.sum_eq_single (i, ⟨k.1, hk2⟩)]
    · rw [if_pos hg0, if_pos ⟨hx0, rfl⟩]
    · intro x _ hx
      split_ifs with h1 h2
      · exfalso; apply hx
        exact S.enum_inj v0 j x _ h2.1 hx0 (h1.trans hg0.symm)
      · rfl
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2
    · exfalso; apply hv; rw [← h1, ← h2.2]; exact S.enum_mem v0 j h2.1
    · rfl
    · rfl

/-- The decomposition of one triangle. -/
noncomputable def P (v0 : V) (j : S.J) : PDecomp V :=
  triDecomp (S.pat j) (S.enum v0 j) (S.enum_inj v0 j)

lemma P_pos (v0 : V) (j : S.J) (x : (S.P v0 j).Occ) :
    ∃ w : LW, used (S.pat j) w = true ∧ (S.P v0 j).pos x = S.enum v0 j w ∧
      ((S.F j w.1).card = 1 → (S.P v0 j).out x = true ∧
        ∀ y : (S.P v0 j).Occ, (S.P v0 j).pos y = (S.P v0 j).pos x → y = x) :=
  ⟨lpos (tab (S.pat j)) x, triDecomp_used _ _ _ x, triDecomp_pos _ _ _ x,
    fun h => triDecomp_single _ _ _ x (by simp [pat, h])⟩

lemma compat (v0 : V) : PDecomp.Compat (S.P v0) where
  out2 := by
    intro j j' x y hjj hxy
    obtain ⟨w, hw, hx, hsing⟩ := S.P_pos v0 j x
    obtain ⟨w', hw', hy, -⟩ := S.P_pos v0 j' y
    refine hsing ?_
    have m1 := S.enum_mem v0 j hw
    have m2 := S.enum_mem v0 j' hw'
    rw [← hx] at m1; rw [← hy, ← hxy] at m2
    exact S.single j j' _ _ _ hjj m1 m2
  three := by
    intro j1 j2 j3 x1 x2 x3 h12 h13 h23 e12 e13
    obtain ⟨w1, hw1, hx1, -⟩ := S.P_pos v0 j1 x1
    obtain ⟨w2, hw2, hx2, -⟩ := S.P_pos v0 j2 x2
    obtain ⟨w3, hw3, hx3, -⟩ := S.P_pos v0 j3 x3
    have m1 := S.enum_mem v0 j1 hw1
    have m2 := S.enum_mem v0 j2 hw2
    have m3 := S.enum_mem v0 j3 hw3
    rw [← hx1] at m1; rw [← hx2, ← e12] at m2; rw [← hx3, ← e13] at m3
    exact S.three _ _ _ _ _ _ _ h12 h13 h23 m1 m2 m3

/-- **The matrix of a fibre system is block-decomposable.** -/
theorem decomposable [Fintype V] : Decomposable S.mat := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · refine PDecomp.decomposable_of_mat ⟨Empty, fun k => k.elim, fun x => x.1.elim, fun x => x.1.elim⟩ ?_
    funext a; exact (hV.false a).elim
  · classical
    refine PDecomp.decomposable_of_mat (PDecomp.sigma (S.compat v0)) ?_
    funext a b
    rw [PDecomp.sigma_mat, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [P, triDecomp_mat]
    simp only [fcnt_eq]

end FibSys

/-! ### Blocks as cyclic tripartite matrices -/

namespace BType

def lfL : BType → List (List ℕ)
  | .I => [[0], [1], []] | .II => [[0], [1], [2]] | .IIIa => [[1, 2], [0], []] | .IIIb => [[0], [1, 2], []]
  | .IV => [[0], [1], [2, 3]] | .V => [[0], [1, 2], [3, 4]] | .pt => [[0], [], []]

/-- Local fibres of a block. -/
def LF (t : BType) (i : Fin 3) : Finset (Fin t.size) :=
  Finset.univ.filter (fun a => a.1 ∈ (t.lfL.getD i.1 []))

theorem LF_mat : ∀ t : BType, ∀ a b : Fin t.size, t.mat a b = ∑ i : Fin 3,
    (ind01 (a ∈ t.LF i) * ind01 (b ∈ t.LF (i + 1)) - ind01 (b ∈ t.LF i) * ind01 (a ∈ t.LF (i + 1))) := by
  decide

theorem LF_disj : ∀ t : BType, ∀ i i' : Fin 3, i ≠ i' → ∀ a : Fin t.size, a ∈ t.LF i → a ∉ t.LF i' := by
  decide

theorem LF_card : ∀ t : BType, ∀ i : Fin 3, (t.LF i).card ≤ 2 := by decide

theorem LF_out : ∀ t : BType, ∀ i : Fin 3, ∀ a : Fin t.size, a ∈ t.LF i → t.outlet a = true →
    (t.LF i).card = 1 := by decide

end BType

namespace FibSys

/-- Rank-one matrices. -/
def rk1 {ι : Type} (p q : ι → ℤ) : Matrix ι ι ℤ := fun a b => p a * q b

lemma sum_ind_image {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → V} (hf : Function.Injective f)
    (L : Finset ι) (v : V) : (∑ a, if f a = v then ind01 (a ∈ L) else 0) = ind01 (v ∈ L.image f) := by
  unfold ind01
  by_cases hv : v ∈ L.image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.sum_eq_single a, if_pos rfl, if_pos ha, if_pos hv]
    · intro b _ hb; rw [if_neg (fun h => hb (hf h))]
    · simp
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h1 h2
    · exact absurd (Finset.mem_image.2 ⟨a, h2, h1⟩) hv
    · rfl
    · rfl

/-- **Every block decomposition is a fibre system** with the same matrix. -/
noncomputable def ofDecomp (P : PDecomp V) : FibSys V where
  J := P.K
  F := fun k i => ((P.b k).t.LF i).image (P.b k).f
  card_le := fun k i => (Finset.card_image_le).trans (BType.LF_card _ i)
  disj := by
    intro k i i' hii
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨a', ha', he⟩ := Finset.mem_image.1 h2
    rw [(P.b k).inj he] at ha'
    exact BType.LF_disj _ i i' hii a ha ha'
  single := by
    intro k k' i i' v hkk h1 h2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨a', ha', he⟩ := Finset.mem_image.1 h2
    have hne : (⟨k, a⟩ : P.Occ) ≠ ⟨k', a'⟩ := fun h => hkk (congrArg Sigma.fst h)
    have ho := (P.outl ⟨k, a⟩ ⟨k', a'⟩ he.symm hne).1
    rw [Finset.card_image_of_injective _ (P.b k).inj]
    exact BType.LF_out _ i a ha ho
  three := by
    intro k1 k2 k3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    obtain ⟨a1, -, rfl⟩ := Finset.mem_image.1 m1
    obtain ⟨a2, -, e2⟩ := Finset.mem_image.1 m2
    obtain ⟨a3, -, e3⟩ := Finset.mem_image.1 m3
    rcases P.three ⟨k1, a1⟩ ⟨k2, a2⟩ ⟨k3, a3⟩ e2.symm e3.symm with h | h | h
    · exact h12 (congrArg Sigma.fst h)
    · exact h13 (congrArg Sigma.fst h)
    · exact h23 (congrArg Sigma.fst h)

lemma ofDecomp_mat (P : PDecomp V) : (ofDecomp P).mat = P.mat := by
  funext v w
  rw [P.mat_apply]
  unfold mat
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ofDecomp]
  unfold BlockEmb.mat
  have hM : (P.b k).t.mat = ∑ i : Fin 3, (rk1 (fun a => ind01 (a ∈ (P.b k).t.LF i))
      (fun b => ind01 (b ∈ (P.b k).t.LF (i + 1))) - rk1 (fun a => ind01 (a ∈ (P.b k).t.LF (i + 1)))
      (fun b => ind01 (b ∈ (P.b k).t.LF i))) := by
    funext a b
    rw [BType.LF_mat, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.sub_apply, rk1]; ring
  rw [hM, push_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push_sub, Matrix.sub_apply]
  unfold rk1
  rw [push_rank1, push_rank1, sum_ind_image (P.b k).inj, sum_ind_image (P.b k).inj,
    sum_ind_image (P.b k).inj, sum_ind_image (P.b k).inj]
  unfold ind01
  split_ifs <;> norm_num

/-- Restriction of a fibre system along an injective map. -/
noncomputable def comap {W : Type} [DecidableEq W] (S : FibSys V) (e : W ↪ V) : FibSys W where
  J := S.J
  F := fun j i => (S.F j i).preimage e (e.injective.injOn)
  card_le := fun j i => (Finset.card_le_card_of_injOn e (fun a ha => Finset.mem_preimage.1 ha) e.injective.injOn).trans (S.card_le j i)
  disj := by
    intro j i i' h
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_preimage] at h1 h2
    exact Finset.disjoint_left.1 (S.disj j i i' h) h1 h2
  single := by
    intro j j' i i' w hjj h1 h2
    rw [Finset.mem_preimage] at h1 h2
    have hc := S.single j j' i i' _ hjj h1 h2
    have hle : ((S.F j i).preimage e (e.injective.injOn)).card ≤ 1 :=
      (Finset.card_le_card_of_injOn e (fun a ha => Finset.mem_preimage.1 ha) e.injective.injOn).trans hc.le
    have hpos : 0 < ((S.F j i).preimage e (e.injective.injOn)).card :=
      Finset.card_pos.2 ⟨w, Finset.mem_preimage.2 h1⟩
    omega
  three := by
    intro j1 j2 j3 i1 i2 i3 w h12 h13 h23 m1 m2 m3
    rw [Finset.mem_preimage] at m1 m2 m3
    exact S.three j1 j2 j3 i1 i2 i3 _ h12 h13 h23 m1 m2 m3

lemma comap_mat {W : Type} [DecidableEq W] (S : FibSys V) (e : W ↪ V) :
    (S.comap e).mat = S.mat.submatrix e e := by
  funext w w'
  simp only [mat, comap, Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  unfold ind01
  simp only [Finset.mem_preimage]

end FibSys

/-- **Full subquivers of block-decomposable quivers are block-decomposable** ([FeST, Remark 4.2]). -/
theorem Decomposable.submatrix {W : Type} [DecidableEq W] [Fintype W] {B : Matrix V V ℤ} (h : Decomposable B)
    (e : W ↪ V) : Decomposable (B.submatrix e e) := by
  obtain ⟨P, -, hm⟩ := h
  have := ((FibSys.ofDecomp P).comap e).decomposable
  rwa [FibSys.comap_mat, FibSys.ofDecomp_mat, hm] at this

end QuiverMutation.FeST
