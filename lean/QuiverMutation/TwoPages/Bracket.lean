import QuiverMutation.TwoPages.Strict

/-! ## A short quotient bracket

Searching from the full coordinate bound is polynomial but needlessly
expensive, even for quotient five. Double until the upper test fails,
then perform the same bounded binary search. Even an inconsistent sign
routine cannot make this loop exceed the bit length of J. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Matrix Costed DyadicDescent
variable {n J w C : ℕ} {U : Mat n} {b : Basis n} {q : Ask n} {φ : Fin n → ℝ}
    {v d : Vec n}

def bracket (q : Ask n) (v d : Vec n) (J : ℕ) : ℕ → ℕ → Costed ℕ
  | 0,_ => pure J
  | f+1,l =>
    if J ≤ l then pure J else do
      if ← test q v d (2*(l:ℤ)+1) then bracket q v d J f (2*l) else pure l

def shortDiv (q : Ask n) (v d : Vec n) (J : ℕ) : Costed (Option ℕ) := do
  let cap ← bracket q v d J J.size 1
  divC q v d cap

lemma bracket_range (q : Ask n) (v d : Vec n) (hj : 1 ≤ J) (f l : ℕ) (hl : 1 ≤ l) :
    1 ≤ (bracket q v d J f l).val ∧ (bracket q v d J f l).val ≤ J := by
  induction f generalizing l with
  | zero => exact ⟨hj,le_rfl⟩
  | succ f ih =>
    rw [bracket];split
    · exact ⟨hj,le_rfl⟩
    · rw [val_bind];split
      · exact ih _ (by omega)
      · exact ⟨hl,by rw [val_pure];omega⟩

lemma bracket_bound (ex : ExactHeight (raw q) φ) (pos : 0 < ev φ d)
    (h : ⌊ev φ v/ev φ d⌋ ≤ 2*(J:ℤ)) (f l : ℕ) :
    ⌊ev φ v/ev φ d⌋ ≤ 2*((bracket q v d J f l).val:ℤ) := by
  induction f generalizing l with
  | zero => exact h
  | succ f ih =>
    rw [bracket];split
    · exact h
    · rw [val_bind];split
      · exact ih _
      · rename_i neg
        have bad : ¬(2*(l:ℤ)+1 ≤ ⌊ev φ v/ev φ d⌋) :=
          fun le => neg ((div_test ex pos _).mpr le)
        rw [val_pure]; omega

lemma shortDiv_ok (ex : ExactHeight (raw q) φ) {k : ℕ}
    (ok : divide (raw q) v d J = some k) : (shortDiv q v d J).val = some k := by
  have pos : 0 < ev φ d := by
    unfold divide at ok;dsimp only at ok;split at ok
    · rename_i h
      obtain ⟨_,_,ht,hn⟩ := h
      simp only [decide_eq_true_eq,ex _,Ne,sign_eq_neg_one_iff,not_lt,ev_sub',ev_smul,
        Bool.not_eq_true',decide_eq_false_iff_not,Int.cast_add,Int.cast_one] at ht hn
      linarith
    · cases ok
  obtain ⟨hk,_,eq⟩ := divide_sound ex pos ok
  have hi : ⌊ev φ v/ev φ d⌋ ≤ 2*(J:ℤ) := by
    have := (divide_sound ex pos ok).2.1;omega
  have a : ev φ d ≤ ev φ v := (one_le_div pos).mp (by
    exact_mod_cast Int.le_floor.mp (show (1:ℤ) ≤ ⌊ev φ v/ev φ d⌋ by omega))
  rw [shortDiv,val_bind,div_val,divide_complete ex pos a (bracket_bound ex pos hi _ _),←eq,Int.toNat_natCast]

/-- Same action selection as `chooseC`, using the narrower search. -/
def moveC (q : Ask n) (b : Basis n) (c : ℤ) (i j : Fin n) (J : ℕ) : Costed (Option (Plane.Move n)) :=
  if c < 0 then pure none else if c = 0 then pure (some ⟨i,j,.sub⟩) else do
    match ← smallC q b c i j with
    | none => pure none
    | some (x,y) =>
      if (← q (b.X y - c • b.X x)) = -1 then
        if c = 2 then do
          let k ← shortDiv q (b.X x) (b.X y-b.X x) J
          pure (k.map fun t => ⟨x,y,.jump t⟩)
        else pure (some ⟨x,y,.flip⟩)
      else pure (some ⟨x,y,.sub⟩)

lemma move_ok (ex : ExactHeight (raw q) φ) {c : ℤ} {i j} {m : Plane.Move n}
    (ok : choose (raw q) b c i j J = some m) : (moveC q b c i j J).val = some m := by
  rw [←choose_val] at ok
  simp only [moveC,chooseC] at ok ⊢
  split;rename_i h;rw [if_pos h] at ok;exact ok
  rename_i hn;rw [if_neg hn] at ok
  split;rename_i h;rw [if_pos h] at ok;exact ok
  rename_i hz;rw [if_neg hz] at ok
  simp only [val_bind] at ok ⊢
  cases e : (smallC q b c i j).val with
  | none => rw [e] at ok;cases ok
  | some p =>
    obtain ⟨x,y⟩ := p;rw [e] at ok
    simp only [val_bind] at ok ⊢
    split
    · rename_i s;rw [if_pos s] at ok
      split
      · rename_i hc;rw [if_pos hc] at ok
        simp only [val_bind,div_val,val_pure] at ok ⊢
        obtain ⟨k,hk,he⟩ := Option.map_eq_some_iff.mp ok
        exact Option.map_eq_some_iff.mpr ⟨k,shortDiv_ok ex hk,he⟩
      · rename_i hc;rw [if_neg hc] at ok;exact ok
    · rename_i s;rw [if_neg s] at ok;exact ok

lemma bracket_cost (r : Room U J w) (h : Cheap q w C) {x y : Vec n}
    (u : fits w x) (v : fits w y) (f l : ℕ) :
    (bracket q x (y-x) J f l).cost ≤ f*C := by
  induction f generalizing l with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    rw [bracket,Nat.succ_mul f C,add_comm (f*C)];split
    · exact Nat.zero_le _
    · rw [cost_bind];apply Nat.add_le_add
      · simp only [test,cost_bind,cost_pure,add_zero]
        exact h _ (divArg r u v (by omega) (by omega))
      · split;exact ih _;exact Nat.zero_le _

theorem shortDiv_cost (r : Room U J w) (h : Cheap q w C) {x y : Vec n}
    (u : fits w x) (v : fits w y) : (shortDiv q x (y-x) J).cost ≤ (w+w+5)*C := by
  rw [shortDiv,cost_bind]
  have sz : J.size ≤ w+1 := SelC.size_le_of_le_two_pow r.cap
  obtain ⟨lo,hi⟩ := bracket_range q x (y-x) r.pos J.size 1 le_rfl
  have room' : Room U (bracket q x (y-x) J J.size 1).val w := ⟨r.nle,lo,hi.trans r.cap,r.inp⟩
  rw [show w+w+5 = (w+1)+(w+4) by omega,Nat.add_mul]
  exact Nat.add_le_add ((bracket_cost r h u v _ _).trans (Nat.mul_le_mul_right _ sz))
    (div_cost room' h u v)

theorem move_cost (r : Room U J w) (h : Cheap q w C) (hb : inBox J b) (i j) :
    (moveC q b (b.contact U i j) i j J).cost ≤ (w+w+8)*C := by
  have rc := contact r hb i j
  have sm := room_col r hb
  have b1 := small_cost r hb h (b.contact U i j) i j
  rw [moveC];split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  rw [cost_bind];cases (smallC q b (b.contact U i j) i j).val with
  | none => simp only [cost_pure,Nat.add_zero];exact b1.trans (Nat.mul_le_mul_right _ (by omega))
  | some p =>
    obtain ⟨x,y⟩ := p
    have b2 := h _ ((((sm y).mono (by omega : w ≤ 5*w+1+w)).sub ((sm x).smul rc)).mono
      (by unfold probeW;omega))
    have b3 := shortDiv_cost r h (sm x) (sm y)
    rw [cost_bind];split_ifs <;> simp only [cost_pure,cost_bind] <;>
      rw [show w+w+8 = (w+w+5)+3 by omega,Nat.add_mul] <;> omega

lemma move_size (hj : 1 ≤ J) {c : ℤ} {i j : Fin n} {m : Plane.Move n}
    (ok : (moveC q b c i j J).val = some m) : Allowed J m := by
  unfold moveC at ok
  split at ok;cases ok
  split at ok
  · cases ok;intro k e;cases e
  rw [val_bind] at ok;split at ok;cases ok
  rw [val_bind] at ok
  split at ok
  · split at ok
    · simp only [shortDiv,val_bind,div_val,val_pure] at ok
      obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp ok
      intro l e;cases e
      exact (jump_size hk).trans (Nat.mul_le_mul_left _ (bracket_range _ _ _ hj _ _ le_rfl).2)
    · cases ok;intro k e;cases e
  · cases ok;intro k e;cases e
end QuiverMutation.TwoPages
