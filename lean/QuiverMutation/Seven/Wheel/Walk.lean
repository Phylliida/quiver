import QuiverMutation.Seven.Reduction

/-! # Reading a rim as a closed string

The endpoint is written twice. A change of starting vertex and a
reversal both preserve a failed parity test. -/
namespace QuiverMutation.Seven.Wheel
open FiniteType
variable {n d : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

def Flow (M : Mat n) (f : ℕ → Fin n) (d : ℕ) :=
  (∀ i < d, 0 < M (f i) (f (i+1))) ∨ (∀ i < d, M (f i) (f (i+1)) < 0)

structure Tour (M T : Mat n) (k : Fin n) (f : ℕ → Fin n) (d : ℕ) : Prop where
  len : 4 ≤ d
  close : f d = f 0
  away : ∀ i, i ≤ d → f i ≠ k
  inj : ∀ i j, i < j → j ≤ d → (i ≠ 0 ∨ j ≠ d) → f i ≠ f j
  edge : ∀ i, i < d → M (f i) (f (i+1)) ≠ 0
  gap : ∀ i j, i+2 ≤ j → j ≤ d → j+2 ≤ d+i → M (f i) (f j) = 0
  bad : ¬ (Odd (edgeSum T f d) ↔ Flow M f d)

lemma of_cycle {w : Fin d → Fin n} (len : 4 ≤ d) (cy : IsChordlessCycle M w)
    (off : ∀ i, w i ≠ k) (fail : ¬ Rule T M w) : Tour M T k (zz w (by omega)) d := by
  have hd : 0 < d := by omega
  refine ⟨len,by rw [zz_end,zz_lt hd hd],fun i _ => zz_ne_k' hd off i,?_,?_,?_,?_⟩
  · intro i j l h b;exact zz_ne' hd cy.inj l h (by omega)
  · intro i l;rw [zz_lt hd l,zz_succ hd l];exact cy.adj _
  · intro i j l h t;exact zz_nonadj hd cy l h (by omega)
  intro h;apply fail;unfold Rule count;rw [w_pos hd]
  have eq (P : ℤ → Prop) : (∀ i < d, P (M (zz w hd i) (zz w hd (i+1)))) ↔
      (∀ i, P (M (w i) (w (finRotate _ i)))) := by
    refine ⟨w_edges hd P,fun g i l => ?_⟩
    rw [zz_lt hd l, zz_succ hd l];exact g _
  exact h.trans (or_congr (eq (0 < ·)) (eq (· < 0)))

lemma of_shift {w : Fin (d+1) → Fin n} (len : 4 ≤ d+1) (cy : IsChordlessCycle M w)
    (off : ∀ i, w i ≠ k) (fail : ¬ Rule T M w) (i : Fin (d+1)) :
    Tour M T k (zz (shiftW i w) (by omega)) (d+1) := by
  apply of_cycle len (shiftW_chordless i cy) (fun _ => off _)
  unfold Rule at *; rwa [count_rotate,shiftW_fwd,shiftW_bwd]

lemma choose_start {w : Fin d → Fin n} (len : 4 ≤ d) (cy : IsChordlessCycle M w)
    (off : ∀ i, w i ≠ k) (fail : ¬ Rule T M w) {a b : Fin d}
    (h : 0 < M k (w a)) (l : M k (w b) < 0) :
    ∃ f, Tour M T k f d ∧ 0 < M k (f 0) ∧ ∃ i < d, M k (f i) < 0 := by
  cases d with
  | zero => omega
  | succ d =>
    let j := b-a
    refine ⟨_,of_shift len cy off fail a,?_,j.val,j.isLt,?_⟩
    · rw [zz_lt _ (by omega)];simpa [shiftW] using h
    · rw [zz_lt _ j.isLt];simpa [shiftW,j] using l

namespace Tour
variable (w : Tour M T k f d)
include w
lemma shift (sk : IsSkew M) {p : ℕ} (hp : p < d) :
    ∃ g, Tour M T k g d ∧ ∀ i, p+i ≤ d → g i = f (p+i) := by
  have len := w.len
  cases d with
  | zero => omega
  | succ d =>
    let c : Fin (d+1) → Fin n := fun i => f i.val
    have hh : 0 < d+1 := by omega
    have z (i : ℕ) (h : i ≤ d+1) : zz c hh i = f i := by
      rcases h.lt_or_eq with l|l
      · rw [zz_lt hh l]
      · rw [l,zz_end,w.close]
    have step (i : Fin (d+1)) : c (finRotate _ i) = f (i.val+1) :=
      (zz_succ hh i.isLt).symm.trans (z _ i.isLt)
    have cyc : IsChordlessCycle M c := by
      refine ⟨by omega,?_,fun i => by rw [step];exact w.edge _ i.isLt,?_⟩
      · intro i j eq;apply Fin.ext;by_contra ne
        rcases lt_or_gt_of_ne ne with h|h
        · exact w.inj _ _ h j.isLt.le (by omega) eq
        · exact w.inj _ _ h i.isLt.le (by omega) eq.symm
      · intro i j ne u v
        have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
        have h1 : j.val ≠ (finRotate _ i).val := fun e => u (Fin.ext e)
        have h2 : i.val ≠ (finRotate _ j).val := fun e => v (Fin.ext e)
        rw [rot_val' (by omega : 1 ≤ d)] at h1 h2
        rcases lt_or_gt_of_ne h with l|l
        · exact w.gap _ _ (by split at h1 <;> omega) j.isLt.le (by split at h2 <;> omega)
        · have := w.gap j.val i.val (by split at h2 <;> omega) i.isLt.le (by split at h1 <;> omega)
          change M (f i.val) (f j.val) = 0;rw [sk,this,neg_zero]
    have bad : ¬Rule T M c := by
      intro h;apply w.bad
      have eq : count T c = edgeSum T f (d+1) := by
        unfold count edgeSum;rw [w_pos hh]
        exact Finset.sum_congr rfl fun i hi => by
          have h := Finset.mem_range.mp hi;rw [z i h.le,z (i+1) h]
      have e (P : ℤ → Prop) : (∀ i, P (M (c i) (c (finRotate _ i)))) ↔
          ∀ i < d+1, P (M (f i) (f (i+1))) := by
        simp_rw [step]; exact ⟨fun g i h => g ⟨i,h⟩,fun g i => g _ i.isLt⟩
      unfold Rule IsFwd IsBwd at h
      rw [eq,e (0 < ·),e (· < 0)] at h; exact h
    let a : Fin (d+1) := ⟨p,hp⟩
    refine ⟨_,of_shift len cyc (fun i => w.away _ i.isLt.le) bad a,?_⟩
    intro i hi
    by_cases l : i < d+1
    · rw [zz_lt _ l,shiftW]; unfold c; rw [Fin.val_add];simp only [a]
      rcases hi.lt_or_eq with b|b
      · rw [add_comm i p,Nat.mod_eq_of_lt b]
      rw [add_comm i p,b,Nat.mod_self,w.close]
    have h : i = d+1 := by omega
    have p0 : p = 0 := by omega
    rw [h,zz_end,shiftW,p0,zero_add,w.close];change c (0+a) = _;rw [zero_add];simp [c,a,p0]

lemma reverse (sk : IsSkew M) (sy : ∀ i j, T i j = T j i) : Tour M T k (fun i => f (d-i)) d := by
  have len := w.len
  refine ⟨len,by simp [w.close],fun _ _ => w.away _ (by omega),?_,?_,?_,?_⟩
  · intro i j l h u;exact Ne.symm (w.inj _ _ (by omega) (by omega) (by omega))
  · intro i h; rw [sk,show d-i=d-(i+1)+1 by omega];exact neg_ne_zero.mpr (w.edge _ (by omega))
  · intro i j l h u;rw [sk,w.gap _ _ (by omega) (by omega) (by omega),neg_zero]
  intro e; apply w.bad
  have eq : edgeSum T (fun i => f (d-i)) d = edgeSum T f d := by
    unfold edgeSum;rw [←Finset.sum_range_reflect (fun j => ind (T (f j) (f (j+1)))) d]
    refine Finset.sum_congr rfl fun i hi => ?_
    have l := Finset.mem_range.mp hi
    rw [sy,show d-1-i=d-(i+1) by omega,show d-(i+1)+1=d-i by omega]
  rw [eq] at e
  apply e.trans
  unfold Flow
  have iff (P : ℤ → Prop) :
      (∀ i < d, P (M (f (d-i)) (f (d-(i+1))))) ↔ ∀ i < d, P (-M (f i) (f (i+1))) := by
    constructor
    · intro h i l;have z := h (d-(i+1)) (by omega)
      rw [show d-(d-(i+1))=i+1 by omega,show d-(d-(i+1)+1)=i by omega,sk] at z;exact z
    · intro h i l;rw [sk,show d-i=d-(i+1)+1 by omega];exact h _ (by omega)
  rw [iff (0 < ·),iff (· < 0)];simp only [neg_pos,neg_neg_iff_pos];exact or_comm
end Tour
end QuiverMutation.Seven.Wheel
