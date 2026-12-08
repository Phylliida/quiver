import QuiverMutation.FiniteType.Game
import QuiverMutation.FiniteType.LeafD
import QuiverMutation.FiniteType.LeafE

/-!
# 2-finite quivers are mutation equivalent to Dynkin quivers (FZFT, milestone M6)

**Theorem 1** ([FZII, Thm 8.6 and Thm 8.1], S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type
classification*, Invent. Math. 154 (2003), arXiv:math/0208229; quiver case). For a connected skew-symmetric
`B` on `n ≥ 1` vertices:
* `twoFinite_iff_dynkin`: `B` is 2-finite iff it is mutation equivalent to an orientation of a Dynkin diagram
  `A_n`, `D_n`, `E_6`, `E_7`, `E_8`;
* `dynkin_type_unique`: the Dynkin type is unique;
* `orientations_mutEquiv`: all orientations of one Dynkin diagram are mutation equivalent.

Proof of "2-finite ⇒ Dynkin" (`dynkin_of_twoFinite`), by induction on `n` (a new argument replacing the case
analysis of [FZII, §9] by the library's source game): delete a vertex keeping the quiver connected
(`exists_relabel_connected_restrict`); by induction the rest is mutation equivalent to a Dynkin quiver, which
we may take to be the standard `X.quiver n`; the source game (`source_game`) makes the whole quiver acyclic
without changing the graph of the rest; an acyclic 2-finite quiver is a forest whose new vertex is a leaf;
by `CKFin.bgp` it is mutation equivalent to `leafQ X n u`, and `leaf_classify_*` finishes.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-! ### Extending a permutation by a fixed last point -/

/-- `π` on `Fin n`, extended by `last ↦ last`. -/
def extLast (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm

@[simp] lemma extLast_castSucc (π : Equiv.Perm (Fin n)) (a : Fin n) :
    extLast π (Fin.castSucc a) = Fin.castSucc (π a) := by
  simp [extLast, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

@[simp] lemma extLast_last (π : Equiv.Perm (Fin n)) : extLast π (Fin.last n) = Fin.last n := by
  simp [extLast, finSuccEquivLast_last]

/-! ### Paths in the deleted quiver -/

lemma upath_of_reach {M : Mat (n + 1)} {a b : Fin n} (h : Relation.ReflTransGen (Adj (dropLast M)) a b) :
    ∃ k f, IsUPathIn M (· ≠ Fin.last n) f k ∧ f 0 = Fin.castSucc a ∧ f k = Fin.castSucc b := by
  induction h with
  | refl => exact ⟨0, fun _ => Fin.castSucc a, ⟨fun _ _ => (Fin.castSucc_lt_last a).ne, fun i hi => by omega⟩,
      rfl, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, f, hf, hf0, hfk⟩ := ih
    rename_i b c _
    refine ⟨k + 1, fun i => if i ≤ k then f i else Fin.castSucc c, ⟨fun i hi => ?_, fun i hi => ?_⟩,
      by simp [hf0], by simp⟩
    · by_cases h : i ≤ k
      · simp only [h, if_true]; exact hf.1 i h
      · simp only [h, if_false]; exact (Fin.castSucc_lt_last c).ne
    · by_cases h : i + 1 ≤ k
      · simp only [h, show i ≤ k by omega, if_true]; exact hf.2 i (by omega)
      · have hik : i = k := by omega
        subst hik
        simp only [le_refl, if_true, h, if_false, hfk]
        exact hbc

/-! ### The main induction -/

/-- **2-finite connected quivers are mutation equivalent to Dynkin quivers** ([FZII, Thm 8.6], quiver case). -/
theorem dynkin_of_twoFinite : ∀ (n : ℕ) (B : Mat n), IsSkew B → IsConnected B → 0 < n → TwoFinite B →
    ∃ X : DynkinFamily, X.Valid n ∧ MutEquiv B (X.quiver n)
  | 0, _, _, _, h, _ => absurd h (lt_irrefl 0)
  | n + 1, B, hB, hconn, _, h2 => by
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · -- one vertex
      subst hn0
      refine ⟨.A, by simp [DynkinFamily.Valid], ?_⟩
      have : B = DynkinFamily.A.quiver 1 := by
        ext i j
        have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
        have hj : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
        rw [hi, hj]
        have := hB 0 0
        simp [DynkinFamily.quiver, FPSTData.dynA]; omega
      rw [this]; exact mutEquiv_refl _
    -- step 1: delete a non-cut vertex (relabelled to `last`)
    obtain ⟨σ, hσc⟩ := exists_relabel_connected_restrict hB hconn hn1
    set B₁ := relabel σ B with hB₁
    have hB₁s : IsSkew B₁ := fun i j => hB _ _
    have h2₁ : TwoFinite B₁ := h2.relabel σ
    have hm₁ : MutEquiv B B₁ := (mutEquiv_relabel B σ).symm
    -- step 2: induction hypothesis on the deleted quiver
    obtain ⟨X, hX, ks, π, hks⟩ := dynkin_of_twoFinite n (dropLast B₁) (isSkew_submatrix hB₁s _) hσc hn1
      (h2₁.submatrix (Fin.castSucc_injective n))
    -- step 3: lift the mutations
    set B₂ := mutateSeq (ks.map Fin.castSucc) B₁ with hB₂
    have hd₂ : dropLast B₂ = relabel π (X.quiver n) := by
      rw [← hks, dropLast, hB₂, submatrix_mutateSeq (Fin.castSucc_injective n)]; rfl
    -- step 4: relabel so that the deleted quiver is exactly `Q`
    set B₃ := relabel (extLast π.symm) B₂ with hB₃
    have hd₃ : dropLast B₃ = X.quiver n := by
      ext a b
      simp only [dropLast, hB₃, submatrix_apply, relabel_apply, extLast_castSucc]
      have := congrFun (congrFun hd₂ (π.symm a)) (π.symm b)
      simp only [dropLast, submatrix_apply, relabel_apply, Equiv.apply_symm_apply] at this
      exact this
    have hB₃s : IsSkew B₃ := fun i j => (mutateSeq_isSkew _ hB₁s) _ _
    have hm₃ : MutEquiv B B₃ :=
      (hm₁.trans (mutEquiv_mutateSeq _ _)).trans (mutEquiv_relabel B₂ _).symm
    have h2₃ : TwoFinite B₃ := h2.of_mutEquiv hm₃
    have hc₃ : IsConnected B₃ := isConnected_relabel (isConnected_mutateSeq (isConnected_relabel hconn σ) _) _
    -- step 5: the source game
    have hrank : RankOn B₃ (· ∈ hLast n) (fun x => x.val) := by
      intro a b ha hb hab
      have ha' := mem_hLast.1 ha; have hb' := mem_hLast.1 hb
      have e : B₃ a b = X.quiver n (a.castPred ha') (b.castPred hb') := by
        rw [← hd₃]; simp [dropLast]
      rw [e] at hab
      have hup := X.quiver_upper n
      have hsk := X.quiver_isSkew n
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hup (b.castPred hb') (a.castPred ha') (by rw [Fin.lt_def]; simpa using hlt)
        rw [hsk] at this; omega
      · have : a.castPred ha' = b.castPred hb' := Fin.ext (by simpa using heq.symm)
        rw [this] at hab; have := hsk (b.castPred hb') (b.castPred hb'); omega
    obtain ⟨ms, hacyc, habs₄⟩ := source_game hB₃s h2₃ (by rw [hd₃]; exact X.posDef_cartan hX) hrank
    set B₄ := mutateSeq ms B₃ with hB₄
    have hB₄s : IsSkew B₄ := mutateSeq_isSkew ms hB₃s
    have hm₄ : MutEquiv B B₄ := hm₃.trans (mutEquiv_mutateSeq _ _)
    have h2₄ : TwoFinite B₄ := h2.of_mutEquiv hm₄
    have hc₄ : IsConnected B₄ := isConnected_mutateSeq hc₃ ms
    have habsQ : ∀ a b, |B₄ (Fin.castSucc a) (Fin.castSucc b)| = |X.quiver n a b| := fun a b => by
      have := habs₄ a b; rw [hd₃] at this; exact this
    -- step 6: the last vertex is a leaf
    have hll : B₄ (Fin.last n) (Fin.last n) = 0 := by have := hB₄s (Fin.last n) (Fin.last n); omega
    obtain ⟨u, hu⟩ : ∃ u : Fin n, B₄ (Fin.last n) (Fin.castSucc u) ≠ 0 := by
      have hr := hc₄ (Fin.last n) (Fin.castSucc ⟨0, hn1⟩)
      rcases Relation.ReflTransGen.cases_head hr with he | ⟨c, hc, -⟩
      · exact absurd he (Fin.castSucc_lt_last _).ne'
      · have hcl : c ≠ Fin.last n := fun e => by rw [e] at hc; exact hc hll
        exact ⟨c.castPred hcl, by simpa using hc⟩
    have hdc : IsConnected (dropLast B₄) := by
      intro a b
      have h := (X.quiver_connected hX) a b
      refine Relation.ReflTransGen.mono (fun x y hxy => ?_) h
      unfold Adj at hxy ⊢
      simp only [dropLast, submatrix_apply]
      intro h0; apply hxy
      have := habsQ x y; rw [h0, abs_zero] at this; exact abs_eq_zero.1 this.symm
    have huniq : ∀ u' : Fin n, B₄ (Fin.last n) (Fin.castSucc u') ≠ 0 → u' = u := by
      intro u' hu'
      obtain ⟨k, f, hf, hf0, hfk⟩ := upath_of_reach (hdc u u')
      have := no_two_nbrs_of_twoFinite_acyclic hB₄s h2₄ hacyc (H := (· ≠ Fin.last n)) (v := Fin.last n)
        (by simp) hf (by rw [hf0]; exact hu) (by rw [hfk]; exact hu')
      rw [hf0, hfk] at this
      exact (Fin.castSucc_injective n this).symm
    -- step 7: `B₄` has the weights of the leaf quiver `leafQ X n u`
    have hlast : ∀ a : Fin n, |B₄ (Fin.last n) (Fin.castSucc a)| = if a = u then 1 else 0 := fun a => by
      by_cases ha : a = u
      · subst ha; rw [if_pos rfl]
        have h1 := h2₄.abs_le (Fin.last n) (Fin.castSucc a)
        have h0 : 0 < |B₄ (Fin.last n) (Fin.castSucc a)| := abs_pos.2 hu
        omega
      · rw [if_neg ha]
        by_contra hne
        exact ha (huniq a fun h0 => hne (by rw [h0, abs_zero]))
    have habsL : ∀ i j, |B₄ i j| = |leafQ X n u i j| := by
      intro i j
      have hsk4 : ∀ x y, |B₄ x y| = |B₄ y x| := fun x y => by rw [hB₄s x y, abs_neg]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rw [hll]; simp [leafQ]
        | cast b => rw [hlast]; simp [leafQ]; split_ifs <;> simp_all [Fin.ext_iff]
      | cast a =>
        induction j using Fin.lastCases with
        | last => rw [hsk4, hlast]; simp [leafQ]; split_ifs <;> simp_all [Fin.ext_iff]
        | cast b => rw [habsQ, leafQ_castSucc]
    have hf₄ := forest_of_twoFinite_acyclic hB₄s h2₄ hacyc
    obtain ⟨ks₅, hks₅⟩ := CKFin.mutEquiv_of_reflTransGen
      (CKFin.bgp hB₄s hacyc hf₄ (leafQ_isSkew X n u) fun i j => (habsL i j).symm)
    have hm₅ : MutEquiv B (leafQ X n u) := hm₄.trans ⟨ks₅, 1, by rw [hks₅, relabel_one]⟩
    have h2₅ : TwoFinite (leafQ X n u) := h2.of_mutEquiv hm₅
    -- step 8: classify the leaf quiver
    obtain ⟨Y, hY, hmY⟩ : ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧
        MutEquiv (leafQ X n u) (Y.quiver (n + 1)) := by
      cases X
      · exact leaf_classify_A n u h2₅
      · exact leaf_classify_D n hX u h2₅
      · exact leaf_classify_E n hX u h2₅
    exact ⟨Y, hY, hm₅.trans hmY⟩

end FiniteType

end QuiverMutation
