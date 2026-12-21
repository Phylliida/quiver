import QuiverMutation.TLPSurf.AnnGauge

/-!
# States of the annulus model and their mutations (TLPSURF4, affine A)

* `AnnTri.exists_bridge`: there is a bridge other than the cut.
* `ASt p q m`: an annulus triangulation together with a cut; `ASt.B` its matrix.
* `ASt.base x k`: the same triangulation cut along a bridge `≠ k` (re-cut if `k` is the cut);
  `ASt.step x k`: the flip at `k` (**`ASt.step_B`**: it is the mutation at `k`).
* `ASt.step_gauge`: the reference degrees under a step (weak certificate, constant `0` or `-1`).
* `ASt.seq`, `ASt.seq_B`; `track_run` (heights change only at mutated labels).
* `tlpOnline_of_closed`: online TLP from a family closed under one step (existential form).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

/-- **There is a bridge other than the cut** (a side of the face on the first copy of the cut). -/
theorem AnnTri.exists_bridge {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T) :
    ∃ d, d ≠ c ∧ IsBr p (T d) := by
  have hp := hT.hp; have hq := hT.hq
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_innerApex hT.tri (a := 0) (c := p + q + 1) hT.edge_s1
    (by omega)
  by_cases hwp : w ≤ p
  · obtain ⟨d, hd, e⟩ := hT.label_of_edge hw4 (by simp only; omega) (by simp only; omega)
    exact ⟨d, hd, by rw [e]; unfold IsBr; simp only; omega⟩
  · obtain ⟨d, hd, e⟩ := hT.label_of_edge hw3 (by simp only; omega) (by simp only; omega)
    exact ⟨d, hd, by rw [e]; unfold IsBr; simp only; omega⟩

/-- An annulus triangulation with a cut. -/
structure ASt (p q m : ℕ) where
  c : Fin (m + 1)
  T : Fin (m + 1) → ℕ × ℕ
  h : AnnTri p q c T

namespace ASt

/-- The matrix of a state. -/
noncomputable def B (x : ASt p q m) : Mat (m + 1) := annB p q x.c x.T

lemma B_isSkew (x : ASt p q m) : IsSkew x.B := annB_isSkew p q x.c x.T

/-- The re-cut along another bridge. -/
noncomputable def recutAt (x : ASt p q m) : ASt p q m :=
  ⟨x.h.exists_bridge.choose, recut p q x.h.exists_bridge.choose x.T,
    x.h.recut x.h.exists_bridge.choose_spec.1 (Prod.mk.eta).symm
      x.h.exists_bridge.choose_spec.2⟩

lemma recutAt_c (x : ASt p q m) : x.recutAt.c ≠ x.c := x.h.exists_bridge.choose_spec.1

lemma recutAt_B (x : ASt p q m) : x.recutAt.B = x.B :=
  annB_recut x.h x.h.exists_bridge.choose_spec.1 (Prod.mk.eta).symm
    x.h.exists_bridge.choose_spec.2

lemma recutAt_kind (x : ASt p q m) (i : Fin (m + 1)) :
    (IsBr p (x.recutAt.T i) ↔ IsBr p (x.T i)) ∧ (IsOut p (x.recutAt.T i) ↔ IsOut p (x.T i)) ∧
    (IsIn p (x.recutAt.T i) ↔ IsIn p (x.T i)) :=
  recut_kind x.h x.h.exists_bridge.choose_spec.1 (Prod.mk.eta).symm
    x.h.exists_bridge.choose_spec.2 i

lemma recutAt_gP (x : ASt p q m) {i j : Fin (m + 1)} (hij : x.B i j ≠ 0) :
    gP p x.recutAt.T i j = gP p x.T i j :=
  recut_gP x.h x.h.exists_bridge.choose_spec.1 (Prod.mk.eta).symm
    x.h.exists_bridge.choose_spec.2 hij

/-- A cut different from `k`. -/
noncomputable def base (x : ASt p q m) (k : Fin (m + 1)) : ASt p q m :=
  if k = x.c then x.recutAt else x

lemma base_c (x : ASt p q m) (k : Fin (m + 1)) : (x.base k).c ≠ k := by
  unfold base; split_ifs with h
  · rw [h]; exact x.recutAt_c
  · exact Ne.symm h

lemma base_B (x : ASt p q m) (k : Fin (m + 1)) : (x.base k).B = x.B := by
  unfold base; split_ifs
  · exact x.recutAt_B
  · rfl

lemma base_kind (x : ASt p q m) (k i : Fin (m + 1)) :
    (IsBr p ((x.base k).T i) ↔ IsBr p (x.T i)) ∧ (IsOut p ((x.base k).T i) ↔ IsOut p (x.T i)) ∧
    (IsIn p ((x.base k).T i) ↔ IsIn p (x.T i)) := by
  unfold base; split_ifs
  · exact x.recutAt_kind i
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

lemma base_gP (x : ASt p q m) (k : Fin (m + 1)) {i j : Fin (m + 1)} (hij : x.B i j ≠ 0) :
    gP p (x.base k).T i j = gP p x.T i j := by
  unfold base; split_ifs
  · exact x.recutAt_gP hij
  · rfl

/-- **The flip at `k`.** -/
noncomputable def step (x : ASt p q m) (k : Fin (m + 1)) : ASt p q m :=
  ⟨(x.base k).c, aflip p q (x.base k).c (x.base k).T k, (x.base k).h.aflip k⟩

/-- **Flips are mutations.** -/
theorem step_B (x : ASt p q m) (k : Fin (m + 1)) : (x.step k).B = mutate k x.B := by
  have h1 := annB_aflip (x.base k).h (Ne.symm (x.base_c k))
  have h2 := x.base_B k
  unfold B at h2 ⊢
  unfold step
  simp only
  rw [h1, h2]

lemma step_T_ne (x : ASt p q m) {k i : Fin (m + 1)} (hi : i ≠ k) :
    (x.step k).T i = (x.base k).T i := aflip_apply_ne _ hi

lemma step_kind (x : ASt p q m) {k i : Fin (m + 1)} (hi : i ≠ k) :
    (IsBr p ((x.step k).T i) ↔ IsBr p (x.T i)) ∧ (IsOut p ((x.step k).T i) ↔ IsOut p (x.T i)) ∧
    (IsIn p ((x.step k).T i) ↔ IsIn p (x.T i)) := by
  rw [x.step_T_ne hi]; exact x.base_kind k i

end ASt

/-- `dstep` only reads the degrees on the arrows. -/
lemma dstep_congr {n : ℕ} {B : Mat n} (hB : IsSkew B) {k : Fin n} {D D' : Fin n → Fin n → ℤ}
    (hD : ∀ i j, 0 < B i j → D i j = D' i j) (s : ℤ) {i j : Fin n}
    (hij : 0 < mutate k B i j) : dstep B k D s i j = dstep B k D' s i j := by
  unfold dstep
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    have hj : j ≠ i := by
      rintro rfl; rw [mutate_apply_k_left] at hij; have := hB j j; linarith
    rw [mutate_apply_k_left] at hij
    rw [hD j i (by have := hB i j; linarith)]
  · rw [if_neg hi, if_neg hi]
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      rw [mutate_apply_k_right] at hij
      rw [hD j i (by have := hB i j; linarith)]
    · rw [if_neg hj, if_neg hj]
      by_cases h0 : 0 < B i j
      · rw [if_pos h0, if_pos h0, hD i j h0]
      · rw [if_neg h0, if_neg h0]
        obtain ⟨p1, p2⟩ := pos_of_mutate' hi hj hij h0
        rw [hD i k p1, hD k j p2]

namespace ASt

/-- **The reference degrees under a step.** -/
theorem step_gauge (x : ASt p q m) (k : Fin (m + 1)) : ∃ cst : ℤ, (cst = 0 ∨ cst = -1) ∧
    ∀ (H : Fin (m + 1) → ℤ) (s : ℤ) (i j : Fin (m + 1)), 0 < (x.step k).B i j →
      dstep x.B k (fun i j => gP p x.T i j + H j - H i) s i j =
        gP p (x.step k).T i j + Function.update H k (H k + s + cst) j -
          Function.update H k (H k + s + cst) i := by
  obtain ⟨cst, hc, W⟩ := (x.base k).h.wcert_aflip (Ne.symm (x.base_c k))
  refine ⟨cst, hc, fun H s i j hij => ?_⟩
  rw [x.step_B] at hij
  have hB := x.B_isSkew
  rw [dstep_congr hB (D' := fun i j => gP p (x.base k).T i j + H j - H i) (fun i j h => by
    simp only; rw [x.base_gP k (ne_of_gt h)]) s hij]
  rw [← x.base_B k] at hij hB
  have := dstep_of_wcert hB W H s i j hij
  rw [x.base_B k] at this
  exact this

/-- Steps along a word. -/
noncomputable def seq (x : ASt p q m) (ks : List (Fin (m + 1))) : ASt p q m := ks.foldl step x

lemma seq_nil (x : ASt p q m) : x.seq [] = x := rfl

lemma seq_cons (x : ASt p q m) (k : Fin (m + 1)) (ks : List (Fin (m + 1))) :
    x.seq (k :: ks) = (x.step k).seq ks := rfl

lemma seq_append (x : ASt p q m) (ks ls : List (Fin (m + 1))) :
    x.seq (ks ++ ls) = (x.seq ks).seq ls := by
  unfold seq; rw [List.foldl_append]

theorem seq_B : ∀ (ks : List (Fin (m + 1))) (x : ASt p q m), (x.seq ks).B = mutateSeq ks x.B
  | [], _ => rfl
  | k :: ks, x => by
    rw [seq_cons, seq_B ks, step_B, mutateSeq_cons]

/-- **Heights along a run**: after a run of a word from an order with degrees `gP + δH`, the final
order has degrees `gP + δH'` for the flipped state, with `H' = H` off the word. -/
theorem track_run : ∀ (ks : List (Fin (m + 1))) (x : ASt p q m) {o o' : Equiv.Perm (Fin (m + 1))}
    {H : Fin (m + 1) → ℤ}, HasCut x.B o (fun i j => gP p x.T i j + H j - H i) →
    LRun x.B o ks o' → ∃ H' : Fin (m + 1) → ℤ, (∀ i, i ∉ ks → H' i = H i) ∧
      HasCut (x.seq ks).B o' (fun i j => gP p (x.seq ks).T i j + H' j - H' i)
  | [], x, o, o', H, hd, hr => by
    cases hr with
    | nil hw => exact ⟨H, fun _ _ => rfl, hd.of_lwEquiv x.B_isSkew hw⟩
  | k :: ks, x, o, o', H, hd, hr => by
    have hB := x.B_isSkew
    cases hr with
    | cons hw hs hr =>
      rename_i o₁ o₂
      obtain ⟨s, -, hc⟩ := hasCut_lStep hB hs (hd.of_lwEquiv hB hw)
      obtain ⟨cst, -, hg⟩ := x.step_gauge k
      have hd2 : HasCut (x.step k).B o₂ (fun i j => gP p (x.step k).T i j +
          Function.update H k (H k + s + cst) j - Function.update H k (H k + s + cst) i) := by
        intro i j hij
        have hij' := hij
        rw [x.step_B] at hij'
        rw [hc i j hij']
        exact hg H s i j hij
      have hr' : LRun (x.step k).B o₂ ks o' := by rw [x.step_B]; exact hr
      obtain ⟨H', h1, h2⟩ := track_run ks (x.step k) hd2 hr'
      refine ⟨H', fun i hi => ?_, by rw [seq_cons]; exact h2⟩
      have hik : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
      rw [h1 i (fun h => hi (List.mem_cons_of_mem _ h)), Function.update_of_ne hik]

end ASt

/-- **Online TLP from a closed family** (existential form of `family_tlpOnline`). -/
theorem tlpOnline_of_closed {n : ℕ} {X : Type*} (Bx : X → Mat n) (Dx : X → Fin n → Fin n → ℤ)
    (hskew : ∀ x, IsSkew (Bx x))
    (hstep : ∀ x k, ∃ x' s, (s = 0 ∨ s = 1) ∧ Bx x' = mutate k (Bx x) ∧
      ∀ i j, 0 < Bx x' i j → 0 ≤ Dx x' i j ∧ dstep (Bx x) k (Dx x) s i j = Dx x' i j)
    {x : X} {o : Equiv.Perm (Fin n)} (ho : TotallyProper (Bx x) o) (hd : HasCut (Bx x) o (Dx x)) :
    TLPOnline (Bx x) o := by
  choose nxt s hs hB hE using hstep
  exact family_tlpOnline (Bx := Bx) (Dx := Dx) (nxt := nxt) hskew hB
    (fun x k => ⟨s x k, hs x k, hE x k⟩) ho hd

end QuiverMutation.TLP.Annulus
