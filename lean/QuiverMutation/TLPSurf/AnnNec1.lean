import QuiverMutation.TLPSurf.AnnRef

/-!
# Necessity: tools (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Preparing comparisons".

* `ASt.exists_heights_of_tlp`: a TLP order has degrees `gP + δH` (consistency is necessary).
* `ASt.recutTo`: the same triangulation cut along another bridge (same matrix, same reference
  degrees on the arrows, same kinds); `ASt.transfer`.
* `ASt.nec_le`: an inequality between the heights of two labels holds if it holds for all height
  vectors with degrees in `{0,1}` and no cut–cut 2-path after a word avoiding them.
* `ASt.exists_insert`: insertion of noncrossing chords by flips away from the cut, keeping labels.
* `ASt.face_arr`: the arrows of a face with labelled sides and their degrees.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

namespace ASt

/-- **Consistency is necessary**: a TLP order has degrees `gP + δH`. -/
theorem exists_heights_of_tlp (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o) :
    ∃ H : Fin (m + 1) → ℤ, HasCut x.B o (x.D H) := by
  have hB := x.B_isSkew
  obtain ⟨o₀, q₀, ho₀, hc₀⟩ := x.exists_refA
  have hw := tlp_wEquiv_of_totallyProper hB htlp ho₀
  obtain ⟨H, hH⟩ := exists_isHeight hB (hw.symm hB)
  refine ⟨H + q₀, fun i j hij => ?_⟩
  rw [hH i j hij, hc₀ i j hij]
  unfold D; simp only [Pi.add_apply]; ring

/-- The triangulation cut along another bridge. -/
noncomputable def recutTo (x : ASt p q m) (d : Fin (m + 1)) (hd : d ≠ x.c) (hb : IsBr p (x.T d)) :
    ASt p q m := ⟨d, recut p q d x.T, x.h.recut hd (Prod.mk.eta).symm hb⟩

lemma recutTo_B (x : ASt p q m) {d : Fin (m + 1)} (hd : d ≠ x.c) (hb : IsBr p (x.T d)) :
    (x.recutTo d hd hb).B = x.B := annB_recut x.h hd (Prod.mk.eta).symm hb

lemma recutTo_gP (x : ASt p q m) {d : Fin (m + 1)} (hd : d ≠ x.c) (hb : IsBr p (x.T d))
    {i j : Fin (m + 1)} (hij : x.B i j ≠ 0) : gP p (x.recutTo d hd hb).T i j = gP p x.T i j :=
  recut_gP x.h hd (Prod.mk.eta).symm hb hij

/-- Heights transfer to another state with the same matrix and reference degrees on arrows. -/
lemma transfer {x y : ASt p q m} (hB : y.B = x.B)
    (hg : ∀ i j, 0 < x.B i j → gP p y.T i j = gP p x.T i j) {o : Equiv.Perm (Fin (m + 1))}
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) : HasCut y.B o (y.D H) := by
  intro i j hij
  rw [hB] at hij
  rw [hd i j hij]; unfold D; rw [hg i j hij]

/-- **Inequalities through a word**, with linear properness of the endpoint. -/
theorem nec_le (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) (ks : List (Fin (m + 1)))
    {e f : Fin (m + 1)} (he : e ∉ ks) (hf : f ∉ ks) {c₀ : ℤ}
    (Hyp : ∀ H' : Fin (m + 1) → ℤ,
      (∀ i j, 0 < (x.seq ks).B i j → 0 ≤ (x.seq ks).D H' i j ∧ (x.seq ks).D H' i j ≤ 1) →
      (∀ a b c', 0 < (x.seq ks).B a b → 0 < (x.seq ks).B b c' →
        ¬ ((x.seq ks).D H' a b = 1 ∧ (x.seq ks).D H' b c' = 1)) → H' e - H' f ≤ c₀) :
    H e - H f ≤ c₀ := by
  obtain ⟨o', hr, hlp⟩ := htlp.2 ks
  obtain ⟨H', h1, h2⟩ := track_run ks x hd hr
  rw [← seq_B] at hlp
  have hB := (x.seq ks).B_isSkew
  have := Hyp H' (fun i j hij => by
      have e2 : cutDeg o' i j = (x.seq ks).D H' i j := h2 i j hij
      rw [← e2]; rcases cutDeg_mem o' i j with h | h <;> rw [h] <;> norm_num)
    (fun a b c' hab hbc => by
      have e1 : cutDeg o' a b = (x.seq ks).D H' a b := h2 a b hab
      have e2 : cutDeg o' b c' = (x.seq ks).D H' b c' := h2 b c' hbc
      rw [← e1, ← e2]
      exact hlp.not_cut_cut hB b hab hbc)
  rw [h1 e he, h1 f hf] at this; exact this

/-- **Insertion of noncrossing chords by flips away from the cut**, keeping labels in `K`. -/
theorem exists_insert (x : ASt p q m) (L : List (ℕ × ℕ))
    (hL : ∀ z ∈ L, z.1 < z.2 ∧ z.2 < p + q + 2) (hLL : ∀ z ∈ L, ∀ w ∈ L, ¬ Cross z w)
    (K : Fin (m + 1) → Prop) (hK : ∀ i, K i → i ≠ x.c → ∀ z ∈ L, ¬ Cross z (x.T i)) :
    ∃ ks : List (Fin (m + 1)), (∀ k ∈ ks, ¬ K k ∧ k ≠ x.c) ∧ (x.seq ks).c = x.c ∧
      (∀ z ∈ L, AE p q x.c (x.seq ks).T z) ∧ ∀ i, K i → (x.seq ks).T i = x.T i := by
  obtain ⟨ks, hks, hE⟩ := exists_insert_list L (x.T ∘ x.c.succAbove) x.h.tri hL hLL
    (fun i' => K (x.c.succAbove i')) (fun i' hi' => hK _ hi' (Fin.succAbove_ne _ _))
  obtain ⟨hc, hT⟩ := seq_of_ne ks x
  refine ⟨ks.map x.c.succAbove, fun k hk => ?_, hc, fun z hz => ?_, fun i hi => ?_⟩
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact ⟨hks k' hk', Fin.succAbove_ne _ _⟩
  · unfold AE; rw [hT]; exact hE z hz
  · by_cases hic : i = x.c
    · have h1 := (x.seq (ks.map x.c.succAbove)).h.cut
      rw [hc] at h1
      rw [hic, h1, x.h.cut]
    · obtain ⟨i', rfl⟩ := exists_pre hic
      have e := congrFun hT i'
      simp only [Function.comp_apply] at e
      rw [e, flipSeq_apply_of_not_mem ks _ (fun h => hks i' h hi)]
      rfl

end ASt

section Face

variable {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

/-- The three arrows of a face `a < b < e` with labelled sides. -/
lemma AnnTri.face_ab_ae {a b e : ℕ} (hbe : b < e) (h : AE p q c T (b, e)) {i j : Fin (m + 1)}
    (hi : Sits p c T i (a, b)) (hj : Sits p c T j (a, e)) : 0 < annB p q c T i j :=
  hT.arr_of_sits hi hj (Or.inl ⟨rfl, hbe, h⟩)

lemma AnnTri.face_ae_be {a b e : ℕ} (hab : a < b) (h : AE p q c T (a, b)) {i j : Fin (m + 1)}
    (hi : Sits p c T i (a, e)) (hj : Sits p c T j (b, e)) : 0 < annB p q c T i j :=
  hT.arr_of_sits hi hj (Or.inr (Or.inl ⟨rfl, hab, h⟩))

lemma AnnTri.face_be_ab {a b e : ℕ} (h : AE p q c T (a, e)) {i j : Fin (m + 1)}
    (hi : Sits p c T i (b, e)) (hj : Sits p c T j (a, b)) : 0 < annB p q c T i j :=
  hT.arr_of_sits hi hj (Or.inr (Or.inr ⟨rfl, h⟩))

/-- The label carrying an edge that is a diagonal or a copy of the cut. -/
lemma AnnTri.sits_of_edge {z : ℕ × ℕ} (hz : AE p q c T z) (h2 : z.1 + 2 ≤ z.2 ∨ z = (p, p + 1)) :
    ∃ j, Sits p c T j z := by
  rcases h2 with h2 | rfl
  · by_cases hs : z.1 = 0 ∧ z.2 = p + q + 1
    · refine ⟨c, Or.inl ?_⟩; rw [hT.cut]; ext <;> simp [hs.1, hs.2]
    · obtain ⟨j, -, hj⟩ := hT.label_of_edge hz h2 hs
      exact ⟨j, Or.inl hj.symm⟩
  · exact ⟨c, Or.inr ⟨rfl, rfl⟩⟩

end Face

end QuiverMutation.TLP.Annulus
