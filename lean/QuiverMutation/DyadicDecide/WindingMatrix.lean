import QuiverMutation.DyadicDecide.WindingFam
import QuiverMutation.DyadicDecide.WindingGJ

/-!
# The rational system of `winding_order` has odd determinant (DYAD3)

For a family `fam` of `k = |colL B|` list cycles with `FInv`, the integer coefficient matrix `Amat` (row of a cycle:
signed counts of its steps along the non-tree arrows, exactly `rowOf`) reduces mod 2 to the restricted GF(2)
vectors (`Amat_mod2`), whose rows are independent (`restricted_LI`); hence `det Amat` is odd and the system is
injective over `ℚ` (`rows_inj`).
-/

namespace QuiverMutation.Dyadic.Wind

open Matrix

variable {m : ℕ} {B : Mat (m + 1)}

/-- The coefficient of a step in column `c` (as in `rowOf`). -/
def coefZ (B : Mat (m + 1)) (e : Fin (m + 1) × Fin (m + 1)) (c : ℕ) : ℤ :=
  if 0 < B e.1 e.2 ∧ e ∈ colL B ∧ (colL B).idxOf e = c then 1
  else if B e.1 e.2 < 0 ∧ (e.2, e.1) ∈ colL B ∧ (colL B).idxOf (e.2, e.1) = c then -1 else 0

lemma rowOf_getD (cs : List (Fin (m + 1))) {j : ℕ} (hj : j < (colL B).length) :
    (rowOf B cs).getD j 0 = (((steps cs).map fun e => coefZ B e j).sum : ℚ) := by
  unfold rowOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  rw [Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  unfold coefZ
  split_ifs <;> simp

lemma rowOf_getD_last (cs : List (Fin (m + 1))) : (rowOf B cs).getD (colL B).length 0 = target B cs := by
  unfold rowOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

lemma rowOf_length (cs : List (Fin (m + 1))) : (rowOf B cs).length = (colL B).length + 1 := by
  simp [rowOf]

/-- The integer coefficient matrix of a family of `k` cycles. -/
def Amat (B : Mat (m + 1)) (fam : List (List (Fin (m + 1)))) (hF : fam.length = (colL B).length) :
    Matrix (Fin (colL B).length) (Fin (colL B).length) ℤ :=
  Matrix.of fun i c => ((steps (fam[i.1]'(by omega))).map fun e => coefZ B e c).sum

lemma ent_rows {fam : List (List (Fin (m + 1)))} (hF : fam.length = (colL B).length) (i c : Fin (colL B).length) :
    ent (fam.map (rowOf B)) i c = (Amat B fam hF i c : ℚ) := by
  have e1 : (fam.map (rowOf B)).getD i [] = rowOf B (fam[i.1]'(by omega)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
  unfold ent Amat
  rw [e1, of_apply]
  exact rowOf_getD _ c.isLt

lemma wf_rows {fam : List (List (Fin (m + 1)))} (hF : fam.length = (colL B).length) :
    WF (colL B).length (fam.map (rowOf B)) := by
  refine ⟨by simp [hF], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp [rowOf_length]

/-! ### Mod 2 -/

lemma idxOf_eq_iff {l : List (Fin (m + 1) × Fin (m + 1))} (hnd : l.Nodup) {x : Fin (m + 1) × Fin (m + 1)}
    (hx : x ∈ l) (c : Fin l.length) : l.idxOf x = c ↔ x = l[c] := by
  constructor
  · intro h
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
    simp only [h] at this; exact this.symm
  · rintro rfl
    have hk := List.idxOf_lt_length_of_mem (List.getElem_mem c.isLt)
    exact hnd.getElem_inj_iff.1 (List.getElem_idxOf hk)

lemma arrow_edgeIdx_inj (hB : IsSkew B) {x y : Fin (m + 1) × Fin (m + 1)} (hx : 0 < B x.1 x.2)
    (hy : 0 < B y.1 y.2) (h : edgeIdx B y.1 y.2 = edgeIdx B x.1 x.2) : y = x := by
  have e := edgeIdx_inj hB hy.ne' hx.ne' h
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only [Prod.mk.injEq] at e hx hy ⊢
  have hab : a ≠ b := ne_of_joined hB hx.ne'
  have hab' : a' ≠ b' := ne_of_joined hB hy.ne'
  have hs := hB a b
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hab' with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1.le, h2.le] at e <;>
    obtain ⟨rfl, rfl⟩ := e
  · exact ⟨rfl, rfl⟩
  · linarith
  · linarith
  · exact ⟨rfl, rfl⟩

lemma coef_mod2 (hB : IsSkew B) {e : Fin (m + 1) × Fin (m + 1)} (he : B e.1 e.2 ≠ 0) (c : Fin (colL B).length) :
    ((coefZ B e c : ℤ) : ZMod 2) = eF B e.1 e.2 (eps B c) := by
  have hc := mem_colL.1 (List.getElem_mem c.isLt)
  have hmemc : (colL B)[c] ∈ colL B := List.getElem_mem c.isLt
  rw [eF_apply]
  unfold coefZ eps
  rcases lt_or_gt_of_ne he with hneg | hpos
  · have hrev : 0 < B e.2 e.1 := by rw [hB]; linarith
    rw [if_neg (fun h => absurd h.1 (not_lt.2 hneg.le)), edgeIdx_comm B e.2 e.1]
    by_cases hm : (e.2, e.1) ∈ colL B ∧ (colL B).idxOf (e.2, e.1) = c
    · have := (idxOf_eq_iff (nodup_colL B) hm.1 c).1 hm.2
      rw [if_pos ⟨hneg, hm⟩, if_pos (by rw [← this])]
      decide
    · rw [if_neg (fun h => hm h.2), if_neg]
      · simp
      · intro h
        have := arrow_edgeIdx_inj (x := (e.2, e.1)) hB hrev hc.1 h
        exact hm ⟨this ▸ hmemc, (idxOf_eq_iff (nodup_colL B) (this ▸ hmemc) c).2 this.symm⟩
  · by_cases hm : e ∈ colL B ∧ (colL B).idxOf e = c
    · have := (idxOf_eq_iff (nodup_colL B) hm.1 c).1 hm.2
      rw [if_pos ⟨hpos, hm⟩, if_pos (by rw [← this])]
      simp
    · rw [if_neg (fun h => hm h.2), if_neg (fun h => absurd h.1 (not_lt.2 hpos.le)), if_neg]
      · simp
      · intro h
        have := arrow_edgeIdx_inj hB hpos hc.1 h
        exact hm ⟨this ▸ hmemc, (idxOf_eq_iff (nodup_colL B) (this ▸ hmemc) c).2 this.symm⟩

/-! ### Odd determinant -/

lemma Amat_mod2 (hB : IsSkew B) {fam : List (List (Fin (m + 1)))} (hF : fam.length = (colL B).length)
    (hI : FInv B fam (fam.map (vecC B))) (i c : Fin (colL B).length) :
    ((Amat B fam hF i c : ℤ) : ZMod 2) = bitsOf (vecC B (fam[i.1]'(by omega))) (eps B c) := by
  have hl : LCyc B (fam[i.1]'(by omega)) := hI.lcyc _ (List.getElem_mem _)
  rw [bitsOf_vecC, csum_apply]
  unfold Amat csum
  rw [of_apply, Int.cast_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun e he => coef_mod2 hB (hl.joined e he) c

theorem Amat_det_ne_zero (hB : IsSkew B) (hconn : IsConnected B) {fam : List (List (Fin (m + 1)))}
    (hF : fam.length = (colL B).length) (hI : FInv B fam (fam.map (vecC B))) : (Amat B fam hF).det ≠ 0 := by
  set A := Amat B fam hF
  have hrows : LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row := by
    refine (linearIndependent_equiv' (finCongr hF.symm) ?_).2 (restricted_LI hB hconn hI)
    funext i c
    simp only [Function.comp_apply, finCongr_apply, Matrix.row, map_apply, eq_intCast]
    rw [Amat_mod2 hB hF hI]
    rfl
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hrows
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
  intro h
  apply hu
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]

/-- **The rational system is injective.** -/
theorem rows_inj (hB : IsSkew B) (hconn : IsConnected B) {fam : List (List (Fin (m + 1)))}
    (hF : fam.length = (colL B).length) (hI : FInv B fam (fam.map (vecC B))) :
    ∀ y : Fin (colL B).length → ℚ, (∀ i < (colL B).length,
      ∑ j : Fin (colL B).length, ent (fam.map (rowOf B)) i j * y j = 0) → y = 0 := by
  intro y hy
  set A := (Amat B fam hF).map (Int.castRingHom ℚ)
  have hdet : A.det ≠ 0 := by
    simp only [A]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [eq_intCast]
    exact_mod_cast Amat_det_ne_zero hB hconn hF hI
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet))
  apply hinj
  rw [Matrix.mulVec_zero]
  funext i
  have := hy i i.isLt
  simp only [Matrix.mulVec, dotProduct, A, map_apply, eq_intCast, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ent_rows hF i j]

/-! ### The wrap cochain solves the system -/

lemma ent_rows_last {fam : List (List (Fin (m + 1)))} (hF : fam.length = (colL B).length) (i : Fin (colL B).length) :
    ent (fam.map (rowOf B)) i (colL B).length = target B (fam[i.1]'(by omega)) := by
  have e1 : (fam.map (rowOf B)).getD i [] = rowOf B (fam[i.1]'(by omega)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
  unfold ent
  rw [e1, rowOf_getD_last]

lemma sum_steps {n : ℕ} {G : Type*} [AddCommMonoid G] (cs : List (Fin n)) (g : Fin n × Fin n → G) :
    ((steps cs).map g).sum = ∑ i : Fin cs.length, g (cs[i], cs[finRotate cs.length i]) := by
  rw [steps_eq_ofFn, List.map_ofFn, List.sum_ofFn]; rfl

lemma all_steps {n : ℕ} (cs : List (Fin n)) (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (steps cs).all (fun e => decide (P e)) = true ↔ ∀ i : Fin cs.length, P (cs[i], cs[finRotate cs.length i]) := by
  rw [List.all_eq_true, steps_eq_ofFn]
  constructor
  · intro h i; exact of_decide_eq_true (h _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  · intro h e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact decide_eq_true (h i)

lemma target_eq (cs : List (Fin (m + 1))) :
    target B cs = ((windTarget B (fun i : Fin cs.length => cs[i]) : ℤ) : ℚ) := by
  unfold target windTarget
  by_cases h1 : IsFwd B (fun i : Fin cs.length => cs[i])
  · rw [if_pos ((all_steps cs (fun e => 0 < B e.1 e.2)).2 h1), if_pos h1]; simp
  · rw [if_neg (fun h => h1 ((all_steps cs (fun e => 0 < B e.1 e.2)).1 h)), if_neg h1]
    by_cases h2 : IsBwd B (fun i : Fin cs.length => cs[i])
    · rw [if_pos ((all_steps cs (fun e => B e.1 e.2 < 0)).2 h2), if_pos h2]; simp
    · rw [if_neg (fun h => h2 ((all_steps cs (fun e => B e.1 e.2 < 0)).1 h)), if_neg h2]; simp

lemma sum_list_swap {α : Type*} {k : ℕ} (L : List α) (f : α → Fin k → ℚ) (x : Fin k → ℚ) :
    ∑ j, (L.map (f · j)).sum * x j = (L.map fun e => ∑ j, f e j * x j).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]

lemma step_sum (hB : IsSkew B) (κ : Fin (m + 1) → Fin (m + 1) → ℤ) (hanti : ∀ v w, κ w v = -κ v w)
    (htree0 : ∀ u v, isTreeE (bfs B).par (u, v) → κ u v = 0) {e : Fin (m + 1) × Fin (m + 1)}
    (he : B e.1 e.2 ≠ 0) :
    ∑ j : Fin (colL B).length, (coefZ B e j : ℚ) * (κ (colL B)[j].1 (colL B)[j].2 : ℚ) = κ e.1 e.2 := by
  unfold coefZ
  rcases lt_or_gt_of_ne he with hneg | hpos
  · have hrev : 0 < B e.2 e.1 := by rw [hB]; linarith
    simp only [if_neg (fun h : 0 < B e.1 e.2 ∧ _ => absurd h.1 (not_lt.2 hneg.le)), hneg, true_and]
    by_cases hm : (e.2, e.1) ∈ colL B
    · rw [Finset.sum_eq_single ⟨(colL B).idxOf (e.2, e.1), List.idxOf_lt_length_of_mem hm⟩]
      · simp only [hm, true_and, if_true]
        have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
        simp only [Fin.getElem_fin, this, hanti e.1 e.2]
        push_cast; ring
      · intro j _ hj
        rw [if_neg (fun h => hj (Fin.ext h.2.symm)), Int.cast_zero, zero_mul]
      · simp
    · have ht : isTreeE (bfs B).par (e.2, e.1) := by
        by_contra h; exact hm (mem_colL.2 ⟨hrev, h⟩)
      rw [isTreeE_swap] at ht
      rw [htree0 _ _ ht]
      simp [hm]
  · simp only [hpos, true_and, if_neg (fun h : B e.1 e.2 < 0 ∧ _ => absurd h.1 (not_lt.2 hpos.le))]
    by_cases hm : e ∈ colL B
    · rw [Finset.sum_eq_single ⟨(colL B).idxOf e, List.idxOf_lt_length_of_mem hm⟩]
      · simp only [hm, true_and, if_true]
        have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
        simp only [Fin.getElem_fin, this]
        push_cast; ring
      · intro j _ hj
        rw [if_neg (fun h => hj (Fin.ext h.2.symm)), Int.cast_zero, zero_mul]
      · simp
    · have ht : isTreeE (bfs B).par e := by
        by_contra h; exact hm (mem_colL.2 ⟨hpos, h⟩)
      rw [htree0 _ _ ht]
      simp [hm]

/-- **The tree-normalized cochain solves the system** of a chordless family. -/
theorem row_eqs (hB : IsSkew B) {fam : List (List (Fin (m + 1)))} (hF : fam.length = (colL B).length)
    (hI : FInv B fam (fam.map (vecC B))) (hch : ∀ cs ∈ fam, findChordP B cs = none)
    (κ : Fin (m + 1) → Fin (m + 1) → ℤ) (hanti : ∀ v w, κ w v = -κ v w)
    (htree0 : ∀ u v, isTreeE (bfs B).par (u, v) → κ u v = 0)
    (hper : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → period κ w = windTarget B w) :
    ∀ i < (colL B).length, resid (colL B).length (ent (fam.map (rowOf B)))
      (fun c => (κ (colL B)[c].1 (colL B)[c].2 : ℚ)) i = 0 := by
  intro i hi
  set cs := fam[i]'(by omega)
  have hl : LCyc B cs := hI.lcyc _ (List.getElem_mem _)
  have hcl := chordless_of_findChordP hB hl (hch cs (List.getElem_mem _))
  unfold resid
  rw [show ent (fam.map (rowOf B)) i (colL B).length = target B cs from ent_rows_last hF ⟨i, hi⟩, target_eq,
    ← hper _ _ hcl]
  have e1 : ∀ j : Fin (colL B).length, ent (fam.map (rowOf B)) i j =
      ((steps cs).map fun e => (coefZ B e j : ℚ)).sum := by
    intro j
    rw [show ent (fam.map (rowOf B)) i j = (Amat B fam hF ⟨i, hi⟩ j : ℚ) from ent_rows hF ⟨i, hi⟩ j]
    unfold Amat
    rw [of_apply, Int.cast_list_sum, List.map_map]; rfl
  simp only [e1]
  rw [sum_list_swap (steps cs) (fun e j => (coefZ B e j : ℚ)) (fun c => (κ (colL B)[c].1 (colL B)[c].2 : ℚ))]
  rw [List.map_congr_left fun e he => step_sum hB κ hanti htree0 (hl.joined e he)]
  rw [sum_steps cs (fun e => (κ e.1 e.2 : ℚ)), period]
  push_cast
  simp only [sub_self]

end QuiverMutation.Dyadic.Wind
