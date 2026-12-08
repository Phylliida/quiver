import QuiverMutation.GIUp.Join
import QuiverMutation.GIUp.HME
import QuiverMutation.CK.GI

/-!
# The lower bound: graph isomorphism reduces to mutation equivalence

PAPER-DRAFT, "Lower bound (GI-hardness)", as a computable reduction. For graphs `G, H` on `Fin p` (adjacency
matrices `A, A'`):
1. `join4` adds four universal vertices: isomorphism is preserved and reflected, minimum degree `≥ 3` (`Join.lean`);
2. `edgesOf J` lists the edges `(i, j)`, `i < j`, of the graph of `J`; `quivN J M` is the quiver `Q_J` on
   `q + M` vertices with three arrows from each vertex to each edge containing it (`M` = number of edges). It is
   `Inv.quiverOfGraph` for the enumeration of the edges by the list (`quivN_eq`);
3. `giToMeq A A'`: if the two edge counts agree, the pair `(Q_{join4 A}, Q_{join4 A'})`; otherwise the pair
   `(0, A₂)` of non-equivalent quivers.

**`giToMeq_iff`**: `G ≅ H` iff the two output quivers are mutation equivalent (by `CK.mutEquiv_quiverOfGraph_iff`);
the first output is acyclic, hence mutation-acyclic (`giToMeq_fst_acyclic`); outputs are skew with entries
`≤ 3` on at most `p + 4 + (p + 4)²` vertices.
-/

namespace QuiverMutation

namespace GIUp

open Matrix SimpleGraph

variable {q : ℕ}

/-- The edges `(i, j)`, `i < j`, of the graph of `J`. -/
def edgesOf (J : Mat q) : List (Fin q × Fin q) :=
  (List.finRange q ×ˢ List.finRange q).filter fun e => decide (e.1 < e.2 ∧ (sgOf J).Adj e.1 e.2)

lemma mem_edgesOf {J : Mat q} {e : Fin q × Fin q} : e ∈ edgesOf J ↔ e.1 < e.2 ∧ (sgOf J).Adj e.1 e.2 := by
  rcases e with ⟨a, b⟩
  simp [edgesOf]

lemma edgesOf_nodup (J : Mat q) : (edgesOf J).Nodup :=
  ((List.nodup_finRange q).product (List.nodup_finRange q)).filter _

lemma length_edgesOf_le (J : Mat q) : (edgesOf J).length ≤ q * q :=
  (List.length_filter_le _ _).trans (by simp [List.length_product])

/-- `v` lies on the `k`-th edge of the list. -/
def onEdge (L : List (Fin q × Fin q)) (k : ℕ) (v : Fin q) : Bool :=
  match L[k]? with
  | some e => decide (v = e.1 ∨ v = e.2)
  | none => false

/-- The block form of `Q_J` with `M` edge nodes. -/
def blockN (J : Mat q) (M : ℕ) : Matrix (Fin q ⊕ Fin M) (Fin q ⊕ Fin M) ℤ := fun x y =>
  match x, y with
  | Sum.inl v, Sum.inr k => if onEdge (edgesOf J) k.val v then 3 else 0
  | Sum.inr k, Sum.inl v => if onEdge (edgesOf J) k.val v then -3 else 0
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

/-- **The quiver `Q_J`** (computable): vertex nodes `0, …, q-1`, edge nodes `q, …, q+M-1`. -/
def quivN (J : Mat q) (M : ℕ) : Mat (q + M) := reindex finSumFinEquiv finSumFinEquiv (blockN J M)

/-- The enumeration of the edges by the list. -/
noncomputable def edgeEquivN (J : Mat q) (M : ℕ) (hM : (edgesOf J).length = M) : Fin M ≃ (sgOf J).edgeSet := by
  refine Equiv.ofBijective (fun k => ⟨s(((edgesOf J).get (Fin.cast hM.symm k)).1,
    ((edgesOf J).get (Fin.cast hM.symm k)).2), ?_⟩) ⟨?_, ?_⟩
  · rw [mem_edgeSet]; exact (mem_edgesOf.1 (List.get_mem _ _)).2
  · intro k k' h
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
    have h1 := (mem_edgesOf.1 (List.get_mem (edgesOf J) (Fin.cast hM.symm k))).1
    have h2 := (mem_edgesOf.1 (List.get_mem (edgesOf J) (Fin.cast hM.symm k'))).1
    have heq : (edgesOf J).get (Fin.cast hM.symm k) = (edgesOf J).get (Fin.cast hM.symm k') := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · have h3 : ((edgesOf J).get (Fin.cast hM.symm k')).2 < ((edgesOf J).get (Fin.cast hM.symm k')).1 := by
          rw [← ha, ← hb]; exact h1
        exact absurd h2 (not_lt.2 h3.le)
    have := (edgesOf_nodup J).get_inj_iff.1 heq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
    rw [mem_edgeSet] at he
    have hne : a ≠ b := he.ne
    rcases lt_or_gt_of_ne hne with hab | hab
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_edgesOf.2 (show (a, b).1 < (a, b).2 ∧ _ from ⟨hab, he⟩))
      refine ⟨Fin.cast hM i, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self, hi]
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (mem_edgesOf.2 (show (b, a).1 < (b, a).2 ∧ _ from ⟨hab, he.symm⟩))
      refine ⟨Fin.cast hM i, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self, hi]
      exact Subtype.ext Sym2.eq_swap

lemma onEdge_iff (J : Mat q) (M : ℕ) (hM : (edgesOf J).length = M) (k : Fin M) (v : Fin q) :
    onEdge (edgesOf J) k.val v = true ↔ v ∈ ((edgeEquivN J M hM k : (sgOf J).edgeSet) : Sym2 (Fin q)) := by
  have hk : k.val < (edgesOf J).length := hM ▸ k.isLt
  simp only [onEdge, List.getElem?_eq_getElem hk, edgeEquivN, Equiv.ofBijective_apply, Sym2.mem_iff,
    decide_eq_true_eq]
  rfl

/-- **`quivN` is `Q_J` of `Inv.quiverOfGraph`.** -/
theorem quivN_eq (J : Mat q) (M : ℕ) (hM : (edgesOf J).length = M) :
    quivN J M = Inv.quiverOfGraph (sgOf J) (edgeEquivN J M hM) := by
  unfold quivN Inv.quiverOfGraph
  congr 1
  ext x y
  rcases x with v | k <;> rcases y with w | l <;> simp only [blockN, Inv.subdivBlock]
  · by_cases h : onEdge (edgesOf J) l.val v = true
    · rw [if_pos h, if_pos ((onEdge_iff J M hM l v).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((onEdge_iff J M hM l v).2 h'))]
  · by_cases h : onEdge (edgesOf J) k.val w = true
    · rw [if_pos h, if_pos ((onEdge_iff J M hM k w).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((onEdge_iff J M hM k w).2 h'))]

lemma quivN_isSkew (J : Mat q) : IsSkew (quivN J (edgesOf J).length) := by
  rw [quivN_eq J _ rfl]; exact Inv.quiverOfGraph_isSkew

lemma quivN_upper (J : Mat q) : UpperLabelled (quivN J (edgesOf J).length) := by
  rw [quivN_eq J _ rfl]; exact Inv.quiverOfGraph_upperLabelled

lemma abs_quivN_le (J : Mat q) (M : ℕ) (i j : Fin (q + M)) : |quivN J M i j| ≤ 3 := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  simp only [quivN, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with v | k <;> rcases y with w | l <;> simp only [blockN] <;> (try split_ifs) <;> norm_num

/-! ### The reduction -/

/-- `A₂`: one arrow. -/
def quivA2 : Mat 2 := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

lemma not_mutEquiv_zero_A2 : ¬ MutEquiv (0 : Mat 2) quivA2 := by
  rintro ⟨ks, π, h⟩
  have h0 : ∀ ks : List (Fin 2), mutateSeq ks (0 : Mat 2) = 0 := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [mutateSeq_cons]
      have : mutate k (0 : Mat 2) = 0 := by ext i j; simp [mutate, pos]
      rw [this, ih]
  rw [h0] at h
  have := congrFun (congrFun h (π.symm 0)) (π.symm 1)
  simp [quivA2] at this

lemma isSkew_zero2 : IsSkew (0 : Mat 2) := fun _ _ => by simp

lemma isSkew_A2 : IsSkew quivA2 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [quivA2]

variable {p : ℕ}

/-- **The reduction of graph isomorphism to mutation equivalence.** -/
def giToMeq (A A' : Mat p) : Σ n, Mat n × Mat n :=
  if (edgesOf (join4 A')).length = (edgesOf (join4 A)).length then
    ⟨_, (quivN (join4 A) (edgesOf (join4 A)).length, quivN (join4 A') (edgesOf (join4 A)).length)⟩
  else ⟨2, (0, quivA2)⟩

lemma giToMeq_of_eq {A A' : Mat p} (hl : (edgesOf (join4 A')).length = (edgesOf (join4 A)).length) :
    giToMeq A A' =
      ⟨_, (quivN (join4 A) (edgesOf (join4 A)).length, quivN (join4 A') (edgesOf (join4 A)).length)⟩ :=
  if_pos hl

lemma giToMeq_of_ne {A A' : Mat p} (hl : ¬ (edgesOf (join4 A')).length = (edgesOf (join4 A)).length) :
    giToMeq A A' = ⟨2, (0, quivA2)⟩ :=
  if_neg hl

lemma edges_eq_of_iso {A A' : Mat p} (h : Nonempty (sgOf A ≃g sgOf A')) :
    (edgesOf (join4 A')).length = (edgesOf (join4 A)).length := by
  obtain ⟨φ⟩ := (join4_iff A A').1 h
  have e := ((edgeEquivN (join4 A) _ rfl).trans φ.mapEdgeSet).trans (edgeEquivN (join4 A') _ rfl).symm
  exact (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- **Correctness of the lower bound reduction.** -/
theorem giToMeq_iff (A A' : Mat p) :
    Nonempty (sgOf A ≃g sgOf A') ↔ MutEquiv (giToMeq A A').2.1 (giToMeq A A').2.2 := by
  by_cases hl : (edgesOf (join4 A')).length = (edgesOf (join4 A)).length
  · rw [giToMeq_of_eq hl]
    simp only
    rw [quivN_eq _ _ rfl, quivN_eq _ _ hl, join4_iff,
      CK.mutEquiv_quiverOfGraph_iff _ _ (three_le_degree_join4 A) (three_le_degree_join4 A')]
  · rw [giToMeq_of_ne hl]
    exact iff_of_false (fun h => hl (edges_eq_of_iso h)) not_mutEquiv_zero_A2

lemma giToMeq_skew (A A' : Mat p) : IsSkew (giToMeq A A').2.1 ∧ IsSkew (giToMeq A A').2.2 := by
  by_cases hl : (edgesOf (join4 A')).length = (edgesOf (join4 A)).length
  · rw [giToMeq_of_eq hl]
    refine ⟨quivN_isSkew _, ?_⟩
    show IsSkew (quivN (join4 A') (edgesOf (join4 A)).length)
    rw [quivN_eq _ _ hl]; exact Inv.quiverOfGraph_isSkew
  · rw [giToMeq_of_ne hl]
    exact ⟨isSkew_zero2, isSkew_A2⟩

/-- **The first output is acyclic**, so the promise "mutation-acyclic" holds. -/
lemma giToMeq_fst_acyclic (A A' : Mat p) : IsAcyclic (giToMeq A A').2.1 := by
  by_cases hl : (edgesOf (join4 A')).length = (edgesOf (join4 A)).length
  · rw [giToMeq_of_eq hl]
    exact (quivN_upper _).isAcyclic
  · rw [giToMeq_of_ne hl]
    exact ⟨1, fun i j _ => by simp⟩

lemma giToMeq_size (A A' : Mat p) : (giToMeq A A').1 ≤ p + 4 + (p + 4) * (p + 4) := by
  by_cases hl : (edgesOf (join4 A')).length = (edgesOf (join4 A)).length
  · rw [giToMeq_of_eq hl]
    have h1 := length_edgesOf_le (join4 A)
    have h2 : (p + 1 + 1 + 1 + 1) * (p + 1 + 1 + 1 + 1) = (p + 4) * (p + 4) := by ring
    simp only
    omega
  · rw [giToMeq_of_ne hl]
    simp only
    omega

lemma giToMeq_abs (A A' : Mat p) :
    (∀ i j, |(giToMeq A A').2.1 i j| ≤ 3) ∧ (∀ i j, |(giToMeq A A').2.2 i j| ≤ 3) := by
  by_cases hl : (edgesOf (join4 A')).length = (edgesOf (join4 A)).length
  · rw [giToMeq_of_eq hl]
    exact ⟨abs_quivN_le _ _, abs_quivN_le _ _⟩
  · rw [giToMeq_of_ne hl]
    refine ⟨fun i j => by simp, fun i j => ?_⟩
    show |quivA2 i j| ≤ 3
    simp only [quivA2]; split_ifs <;> norm_num

end GIUp

end QuiverMutation
