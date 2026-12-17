import QuiverMutation.DyadicDecide.WindingOK

/-! Tree-normalized exponents without finding a preliminary order. The
signed sum on both pieces is retained; no independent cycle basis or
rational linear system is used. -/
namespace QuiverMutation.Plane.Laurent
open Dyadic Dyadic.Wind
variable {m : ℕ} {B : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}

def splitSum (B : Mat (m+1)) : ℕ → List (Fin (m+1)) → ℤ
  | 0, _ => 0
  | f+1, c => match findChordP B c with
    | none => (target B c).num
    | some (i,j) => splitSum B f ((c.drop i).take (j-i+1)) +
                     splitSum B f (c.drop j ++ c.take (i+1))

lemma split_correct (hb : IsSkew B) (ho : InLambda B o) (f : ℕ) (c : List (Fin (m+1)))
    (cy : LCyc B c) (len : c.length ≤ f) :
    splitSum B f c = csum (kapT B o) c ∧ |splitSum B f c| ≤ (c.length:ℤ)-2 := by
  induction f generalizing c with
  | zero => have := cy.three;omega
  | succ f ih =>
    rw [splitSum]
    cases e : findChordP B c with
    | none =>
      have h := kapT_period hb ho _ _ (chordless_of_findChordP hb cy e)
      simp only [target_eq,Rat.num_intCast,csum,sum_steps,←h]
      constructor
      · rfl
      · rw [h];have l := cy.three;unfold windTarget;split_ifs <;> norm_num <;> omega
    | some ij =>
      obtain ⟨i,j⟩ := ij
      obtain ⟨l,r,sl,sr,-⟩ := split_spec hb cy e
      obtain ⟨hij,hj,-⟩ := findChordP_some e
      simp only at hij hj l r sl sr ⊢
      obtain ⟨el,bl⟩ := ih _ l (by omega)
      obtain ⟨er,br⟩ := ih _ r (by omega)
      refine ⟨?_,(abs_add_le _ _).trans ((add_le_add bl br).trans ?_)⟩
      · obtain ⟨e1,e2,e3,-⟩ := chord_lists c hij hj
        rw [el,er,e2,e3]
        conv_rhs => rw [e1]
        exact (csum_split _ (fun a b => by rw [kapT_anti hb o a b, add_neg_cancel]) _ _ _ _ _).symm
      · simp only [List.length_take,List.length_drop,List.length_append];omega

/-- For a<b use the path a to b. Its closing step is b to a. -/
def lower (B : Mat (m+1)) (a b : Fin (m+1)) : ℤ :=
  let s := bfs B
  if isTreeE s.par (a,b) then 0 else
  let c := treePath s.par (depthF s) a b
  splitSum B c.length c

def coeff (B : Mat (m+1)) (i j : Fin (m+1)) : ℤ :=
  if B i j = 0 then 0 else if i < j then -lower B i j else lower B j i

lemma lower_spec (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o)
    {a b : Fin (m+1)} (lt : a < b) (nz : B a b ≠ 0) :
    lower B a b = kapT B o b a ∧ |lower B a b| ≤ (m:ℤ)-1 := by
  have : 1 ≤ m := by omega
  unfold lower;dsimp only
  split
  · rename_i t
    rw [kapT_anti hb o,kapT_tree' hb co o t];simp;omega
  · rename_i t
    have edge : (a,b) ∈ edgesL B := mem_edgesL.mpr ⟨lt,nz⟩
    have cy := (fund_spec hb co edge t).1
    obtain ⟨e,h⟩ := split_correct hb ho _ _ cy le_rfl
    refine ⟨e.trans ?_, h.trans ?_⟩
    · obtain ⟨tp,tr,td⟩ := bfs_tree co
      obtain ⟨-,hd,hl,ch⟩ := treePath_spec (fun v p h => (tp v p h).2) tr td lt.ne
      generalize treePath _ _ a b = P at hd hl ch ⊢
      cases P with
      | nil => simp at hd
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hd
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),Option.some.injEq] at hl
        rw [csum_cons,psum_append_single,hl,psum_chain_zero _ (fun i j h => kapT_tree' hb co o h) _ ch,zero_add,hd]
    · have cl := List.Nodup.length_le_card cy.nodup
      rw [Fintype.card_fin] at cl;omega

lemma coeff_spec (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o)
    {i j : Fin (m+1)} (nz : B i j ≠ 0) :
    coeff B i j = kapT B o i j ∧ |coeff B i j| ≤ (m:ℤ)-1 := by
  unfold coeff; rw [if_neg nz]
  rcases lt_or_gt_of_ne (ne_of_joined hb nz) with e|e
  · obtain ⟨a,b⟩ := lower_spec hb co ho e nz
    rw [if_pos e,abs_neg];exact ⟨by rw [a,kapT_anti hb o,neg_neg], b⟩
  · rw [if_neg e.not_gt];exact lower_spec hb co ho e (by rw [hb];omega)

/-- Exponent on either directed matrix entry. Reverse traversal of an
arrow uses `1-k` in the pencil but `-k` in the cochain. -/
def power (B : Mat (m+1)) (i j : Fin (m+1)) : ℤ :=
  coeff B i j + if B i j < 0 then 1 else 0

def gauge (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) : ℤ :=
  hpot (bfs B).par (eta B o) (depthF (bfs B) i) i

lemma power_eq (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o)
    {i j : Fin (m+1)} (nz : B i j ≠ 0) :
    power B i j = gauge B o i - gauge B o j + (if opos o i < opos o j then 0 else 1) := by
  rw [power,(coeff_spec hb co ho nz).1];unfold kapT gauge eta
  have ne : opos o i ≠ opos o j := by
    intro e;exact ne_of_joined hb nz (o.symm.injective (Fin.ext e))
  split_ifs <;> omega

end QuiverMutation.Plane.Laurent
