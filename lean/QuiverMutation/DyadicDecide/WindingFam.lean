import QuiverMutation.DyadicDecide.WindingRestrict

/-!
# The fundamental cycles, and independence on the non-tree edges (DYAD3)

* `fam0_finv`: the fundamental cycles `fam0 B` (connected skew `B`) satisfy `FInv` (list cycles; their vectors
  restricted to the non-tree edges are distinct unit vectors, hence independent).
* `restricted_LI`: for any family with `FInv`, the vectors restricted to the non-tree arrows `colL B`
  (coordinate `c ↦ edgeIdx colL[c]`) are linearly independent (tree lemma).
-/

namespace QuiverMutation.Dyadic.Wind

open Matrix

variable {m : ℕ} {B : Mat (m + 1)}

lemma bfs_tree (hconn : IsConnected B) :
    (∀ v p, (bfs B).par v = some p → B p v ≠ 0 ∧ depthF (bfs B) v = depthF (bfs B) p + 1) ∧
    (∀ u v, (bfs B).par u = none → (bfs B).par v = none → u = v) ∧
    (∀ v, (bfs B).par v = none → depthF (bfs B) v = 0) := by
  obtain ⟨-, -, h0, hpar⟩ := bfs_spec hconn
  obtain ⟨hd0, hd⟩ := depth_spec hconn
  have hn : ∀ v, (bfs B).par v = none → v = 0 := fun v hv => by
    by_contra h; obtain ⟨p, hp, -⟩ := hpar v h; rw [hv] at hp; exact absurd hp (by simp)
  exact ⟨hd, fun u v hu hv => (hn u hu).trans (hn v hv).symm, fun v hv => by rw [hn v hv]; exact hd0⟩

lemma psum_chain_zero {G : Type*} [AddCommGroup G] (F : Fin (m + 1) → Fin (m + 1) → G)
    {R : Fin (m + 1) → Fin (m + 1) → Prop} (hF : ∀ u w, R u w → F u w = 0) :
    ∀ L : List (Fin (m + 1)), L.IsChain R → psum F L = 0
  | [], _ => rfl
  | [_], _ => rfl
  | u :: w :: L, h => by
    rw [psum, hF u w (List.isChain_cons_cons.1 h).1, psum_chain_zero F hF (w :: L) (List.isChain_cons_cons.1 h).2,
      add_zero]

lemma treePair_joined (hB : IsSkew B) (hconn : IsConnected B) {u w : Fin (m + 1)}
    (h : (bfs B).par u = some w ∨ (bfs B).par w = some u) : B u w ≠ 0 := by
  rcases h with h | h
  · have := ((bfs_tree hconn).1 u w h).1; rw [hB]; exact neg_ne_zero.2 this
  · exact ((bfs_tree hconn).1 w u h).1

/-- The fundamental cycle of a non-tree edge is a list cycle; its vector at a non-tree edge index `j` is the
indicator of its own edge. -/
lemma fund_spec (hB : IsSkew B) (hconn : IsConnected B) {a b : Fin (m + 1)} (hab : (a, b) ∈ edgesL B)
    (hnt : ¬ isTreeE (bfs B).par (a, b)) :
    LCyc B (treePath (bfs B).par (depthF (bfs B)) a b) ∧
    ∀ j (hj : j < (edgesL B).length), ¬ isTreeE (bfs B).par (edgesL B)[j] →
      csum (eF B) (treePath (bfs B).par (depthF (bfs B)) a b) j = if j = edgeIdx B a b then 1 else 0 := by
  obtain ⟨hlt, hB0⟩ := mem_edgesL.1 hab
  simp only at hlt hB0
  obtain ⟨tpar, troot, td0⟩ := bfs_tree hconn
  obtain ⟨hnd, hhd, hlast, hch⟩ := treePath_spec (fun v p h => (tpar v p h).2) troot td0 hlt.ne
  set P := treePath (bfs B).par (depthF (bfs B)) a b
  obtain ⟨t, T, hP⟩ := List.exists_cons_of_ne_nil (fun e : P = [] => by rw [e] at hhd; simp at hhd)
  rw [hP, List.head?_cons, Option.some.injEq] at hhd
  subst hhd
  have hlastT : (t :: T).getLast (List.cons_ne_nil _ _) = b := by
    rw [hP, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast; exact hlast
  rw [hP] at hnd hch ⊢
  refine ⟨⟨?_, hnd, hch.imp fun u w h => treePair_joined hB hconn h, ?_⟩, ?_⟩
  · -- length ≥ 3
    by_contra hlen
    push Not at hlen
    cases T with
    | nil => simp at hlastT; exact hlt.ne hlastT
    | cons x T =>
      cases T with
      | nil =>
        simp only [List.getLast_cons_cons, List.getLast_singleton] at hlastT
        subst hlastT
        exact hnt ((List.isChain_pair (R := fun u w => (bfs B).par u = some w ∨ (bfs B).par w = some u)).1 hch)
      | cons y T => simp only [List.length_cons] at hlen; omega
  · intro u hu w hw
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlastT, Option.mem_some_iff] at hu
    rw [List.head?_cons, Option.mem_some_iff] at hw
    subst hu; subst hw
    rw [hB]; exact neg_ne_zero.2 hB0
  · intro j hj hjnt
    rw [csum_apply, csum_cons, psum_append_single, hlastT,
      psum_chain_zero _ (fun u w h => ?_) _ hch, zero_add]
    · show eF B b t j = _
      rw [eF_apply, edgeIdx_comm]
    · show eF B u w j = 0
      rw [eF_apply, if_neg]
      intro e
      have hj' := edgesL_edgeIdx hB (treePair_joined hB hconn h)
      apply hjnt
      simp only [← e] at hj'
      rw [hj']
      unfold isTreeE at h ⊢
      rcases le_total u w with huw | huw
      · simp only [min_eq_left huw, max_eq_right huw]; exact h
      · simp only [min_eq_right huw, max_eq_left huw]; exact h.symm

lemma LIL_map (fam : List (List (Fin (m + 1)))) (f : List (Fin (m + 1)) → ℕ) :
    LIL (fam.map f) ↔ LinearIndependent (ZMod 2) (fun i : Fin fam.length => bitsOf (f fam[i])) := by
  unfold LIL
  refine linearIndependent_equiv' (finCongr (List.length_map ..)) ?_
  funext i
  simp

/-- **The fundamental cycles** satisfy the invariant of the splitting loops. -/
theorem fam0_finv (hB : IsSkew B) (hconn : IsConnected B) : FInv B (fam0 B) ((fam0 B).map (vecC B)) := by
  set NT := (edgesL B).filter fun e => ¬ isTreeE (bfs B).par e
  have hfam : fam0 B = NT.map fun e => treePath (bfs B).par (depthF (bfs B)) e.1 e.2 := rfl
  have hNT : ∀ e ∈ NT, e ∈ edgesL B ∧ ¬ isTreeE (bfs B).par e := fun e he => by
    simpa [NT] using he
  refine ⟨rfl, fun cs hcs => ?_, ?_⟩
  · rw [hfam, List.mem_map] at hcs
    obtain ⟨e, he, rfl⟩ := hcs
    exact (fund_spec hB hconn (hNT e he).1 (hNT e he).2).1
  · rw [LIL_map, Fintype.linearIndependent_iff]
    intro g hg i
    have hlen : (fam0 B).length = NT.length := by rw [hfam, List.length_map]
    have hl' : ∀ l : Fin (fam0 B).length, (l : ℕ) < NT.length := fun l => by rw [← hlen]; exact l.isLt
    have hndNT : NT.Nodup := (nodup_edgesL B).filter _
    have hfl : ∀ l : Fin (fam0 B).length, (fam0 B)[l] =
        treePath (bfs B).par (depthF (bfs B)) (NT[l.1]'(hl' l)).1 (NT[l.1]'(hl' l)).2 := by
      intro l; simp [hfam]
    set ei := NT[i.1]'(hl' i)
    have hei := hNT ei (List.getElem_mem _)
    have hord := mem_edgesL.1 hei.1
    have hjlt := edgeIdx_lt hB hord.2
    have hjnt : ¬ isTreeE (bfs B).par (edgesL B)[edgeIdx B ei.1 ei.2] := by
      rw [edgesL_edgeIdx hB hord.2, min_eq_left hord.1.le, max_eq_right hord.1.le]; exact hei.2
    have hfs : ∀ l : Fin (fam0 B).length, bitsOf (vecC B (fam0 B)[l]) (edgeIdx B ei.1 ei.2) =
        if edgeIdx B ei.1 ei.2 = edgeIdx B (NT[l.1]'(hl' l)).1 (NT[l.1]'(hl' l)).2 then 1 else 0 := by
      intro l
      have hl := hNT (NT[l.1]'(hl' l)) (List.getElem_mem _)
      rw [hfl l, bitsOf_vecC]
      exact (fund_spec hB hconn hl.1 hl.2).2 _ hjlt hjnt
    have h0 := congrFun hg (edgeIdx B ei.1 ei.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single i] at h0
    · rw [hfs i, if_pos rfl, mul_one] at h0
      exact h0
    · intro l _ hl
      rw [hfs l, if_neg, mul_zero]
      intro e
      have h1 := (hNT _ (List.getElem_mem (hl' l))).1
      rw [edgeIdx_of_mem hei.1, edgeIdx_of_mem h1] at e
      have e2 := (List.idxOf_inj hei.1 (y := _)).1 e
      exact hl (Fin.ext ((hndNT.getElem_inj_iff).1 e2.symm))
    · simp

/-- The `edgesL`-coordinate of the `c`-th non-tree arrow. -/
def eps (B : Mat (m + 1)) (c : Fin (colL B).length) : ℕ := edgeIdx B (colL B)[c].1 (colL B)[c].2

lemma LCyc.joined {cs : List (Fin (m + 1))} (h : LCyc B cs) : ∀ e ∈ steps cs, B e.1 e.2 ≠ 0 := fun e he => by
  obtain ⟨i, rfl⟩ := mem_steps he; exact h.adj i

/-- Every non-tree edge is the coordinate of a non-tree arrow. -/
lemma exists_eps (hB : IsSkew B) {j : ℕ} (hj : j < (edgesL B).length) (hnt : ¬ isTreeE (bfs B).par (edgesL B)[j]) :
    ∃ c : Fin (colL B).length, eps B c = j := by
  have hmem := mem_edgesL.1 (List.getElem_mem hj)
  set e := (edgesL B)[j] with he
  obtain ⟨ar, har, hidx⟩ : ∃ ar ∈ colL B, edgeIdx B ar.1 ar.2 = edgeIdx B e.1 e.2 := by
    rcases lt_or_gt_of_ne hmem.2 with hneg | hpos
    · refine ⟨(e.2, e.1), mem_colL.2 ⟨by rw [hB]; linarith, ?_⟩, edgeIdx_comm B _ _⟩
      rw [isTreeE_swap]; exact hnt
    · exact ⟨e, mem_colL.2 ⟨hpos, hnt⟩, rfl⟩
  refine ⟨⟨(colL B).idxOf ar, List.idxOf_lt_length_of_mem har⟩, ?_⟩
  unfold eps
  simp only [Fin.getElem_fin, List.getElem_idxOf]
  rw [hidx, edgeIdx_of_mem (List.getElem_mem hj)]
  have hk := List.idxOf_lt_length_of_mem (List.getElem_mem hj)
  exact (nodup_edgesL B).getElem_inj_iff.1 (List.getElem_idxOf hk)

/-- **Independence on the non-tree arrows** (tree lemma). -/
theorem restricted_LI (hB : IsSkew B) (hconn : IsConnected B) {fam : List (List (Fin (m + 1)))}
    (hI : FInv B fam (fam.map (vecC B))) :
    LinearIndependent (ZMod 2)
      (fun i : Fin fam.length => fun c : Fin (colL B).length => bitsOf (vecC B fam[i]) (eps B c)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hLI := hI.indep
  rw [LIL_map, Fintype.linearIndependent_iff] at hLI
  apply hLI g
  have hlc : ∀ i : Fin fam.length, LCyc B fam[i] := fun i => hI.lcyc _ (List.getElem_mem _)
  funext j
  by_cases hj : j < (edgesL B).length
  · refine tree_lemma hB hconn _ (fun v => ?_) (fun j' hj' hnt => ?_) j hj
    · rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, bitsOf_vecC, degL_csum hB v (hlc i).joined, smul_zero]
    · obtain ⟨c, hc⟩ := exists_eps hB hj' hnt
      have := congrFun hg c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      rw [← hc]; exact this
  · push Not at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [bitsOf_vecC, csum_eF_high hB (hlc i).joined hj, mul_zero]

end QuiverMutation.Dyadic.Wind
