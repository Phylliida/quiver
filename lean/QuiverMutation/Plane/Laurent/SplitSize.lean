import QuiverMutation.Plane.Laurent.Cochain
/-! Both halves are visited, but the number of recursive calls is linear
in the cycle length. No compatible order is assumed in this file. -/
namespace QuiverMutation.Plane.Laurent
open Dyadic Dyadic.Wind
variable {m : ℕ} {B : Mat (m+1)}

def counted (B : Mat (m+1)) : ℕ → List (Fin (m+1)) → ℤ × ℕ
  | 0, _ => (0,1)
  | f+1, c => match findChordP B c with
    | none => ((target B c).num,1)
    | some (i,j) =>
      let a := counted B f ((c.drop i).take (j-i+1))
      let b := counted B f (c.drop j ++ c.take (i+1))
      (a.1+b.1,a.2+b.2+1)

theorem counted_spec (hb : IsSkew B) (f : ℕ) (c : List (Fin (m+1))) (cy : LCyc B c) :
    (counted B f c).1 = splitSum B f c ∧ (counted B f c).2 + 5 ≤ 2*c.length ∧
    |splitSum B f c| ≤ (c.length:ℤ)-2 := by
  have len := cy.three
  induction f generalizing c with
  | zero => exact ⟨rfl,by dsimp [counted];omega,by rw [splitSum,abs_zero];omega⟩
  | succ f ih =>
    rw [counted,splitSum];cases e : findChordP B c with
    | none =>
      simp only [target_eq,Rat.num_intCast];unfold windTarget;split_ifs <;> norm_num <;> omega
    | some ij =>
      obtain ⟨i,j⟩ := ij
      obtain ⟨l,r,-⟩ := split_spec hb cy e
      obtain ⟨a,ac,av⟩ := ih _ l l.three
      obtain ⟨b,bc,bv⟩ := ih _ r r.three
      obtain ⟨lt,hi,-⟩ := findChordP_some e
      simp only at a b ac av bc bv lt hi ⊢
      refine ⟨by rw [a,b],?_,(abs_add_le _ _).trans ((add_le_add av bv).trans ?_)⟩
      all_goals simp only [List.length_take,List.length_drop,List.length_append] at *;omega

lemma lower_bound (hb : IsSkew B) (co : IsConnected B) {i j : Fin (m+1)}
    (lt : i < j) (nz : B i j ≠ 0) : |lower B i j| ≤ (m:ℤ)-1 := by
  unfold lower;dsimp only;split
  · rw [abs_zero];omega
  · rename_i t
    have edge : (i,j) ∈ edgesL B := mem_edgesL.mpr ⟨lt,nz⟩
    have cy := (fund_spec hb co edge t).1
    have cl := List.Nodup.length_le_card cy.nodup
    rw [Fintype.card_fin] at cl
    exact (counted_spec hb _ _ cy).2.2.trans (by omega)

theorem coeff_bound (hb : IsSkew B) (co : IsConnected B) {i j : Fin (m+1)} (nz : B i j ≠ 0) :
    |coeff B i j| ≤ (m:ℤ)-1 := by
  rw [coeff,if_neg nz]
  rcases lt_or_gt_of_ne (ne_of_joined hb nz) with h|h
  · rw [if_pos h,abs_neg];exact lower_bound hb co h nz
  · rw [if_neg h.not_gt];exact lower_bound hb co h (by rw [hb];omega)
end QuiverMutation.Plane.Laurent
