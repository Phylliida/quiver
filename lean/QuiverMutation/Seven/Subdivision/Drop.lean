import QuiverMutation.Seven.Subdivision.Turn

/-! # Deleting a through-vertex in the middle of a wire -/
namespace QuiverMutation.Seven.Subdivision
variable {n : ℕ} {A B : Mat n} {U : Set (Fin n)} {f : ℕ → Fin n} {a d : ℕ}

lemma of_through (sk : IsSkew B) {x z y : Fin n} (xz : x ≠ z) (yz : y ≠ z) (xy : x ≠ y)
    (unit : |B x z| = 1) (dir : B x z = B z y) (none : B x y = 0)
    (only : ∀ i, i ≠ x → i ≠ y → B z i = 0) : Split (mutate z B) B x y z := by
  have shortcut : mutate z B x y = B x z := by
    rw [mutate,if_neg (not_or_intro xz yz),none,←dir]
    rcases isUnit_sign unit with h|h <;> rw [h] <;> norm_num [pos]
  refine ⟨mutate_isSkew sk,sk,xy,xz,yz,by rwa [shortcut],none,shortcut.symm,
    dir.symm.trans shortcut.symm,only,?_⟩
  intro i j u v diff
  by_cases h : i = j
  · subst j;have := sk i i; have := mutate_isSkew (k:=z) sk i i; omega
  symm;apply unchanged u v
  by_cases l : i ≠ x ∧ i ≠ y
  · left;rw [sk,only _ l.1 l.2,neg_zero]
  right;apply only <;> unfold Pair at diff <;> grind

lemma order (a : ℕ) : StrictMono (lift a) := by intro i j h;unfold lift; split_ifs <;> omega
lemma skip (a i : ℕ) : lift a i ≠ a+1 := by unfold lift; split <;> omega

def short (f : ℕ → Fin n) (a i : ℕ) := f (lift a i)
lemma short_left : short f a 0 = f 0 := by simp [short,lift]
lemma short_last (h : a+2 < d) : short f a (d-1) = f d := by
  rw [short,lift,if_neg (by omega),Nat.sub_add_cancel (by omega)]
lemma short_mark (h : a+2 < d) : short f a (d-1-1) = f (d-1) := by
  rw [short,lift,if_neg (by omega),Nat.sub_add_cancel (by omega)]
lemma short_in {x} (h : Inside (short f a) (d-1) x) : Inside f d x := by
  obtain ⟨i,l,u,rfl⟩ := h;exact ⟨lift a i,by unfold lift;split <;> omega,by unfold lift;split <;> omega,rfl⟩

section
variable (c : Cord B U f d) (h : a+2 < d)
include c h
lemma skip_ne (i) (l : i ≤ d-1) : short f a i ≠ f (a+1) :=
  c.apart (show lift a i ≤ d by unfold lift;split <;> omega) (by omega) (skip a i)

variable (s : Split A B (f a) (f (a+2)) (f (a+1)))
include s
lemma short_value (i) (l : i < d-1) :
    A (short f a i) (short f a (i+1)) = B (f (lift a i)) (f (lift a i+1)) := by
  by_cases e : i=a
  · subst i; simp only [short,lift,le_refl,if_true,show ¬a+1 ≤ a by omega,if_false];exact s.left.symm
  have ne (j) (u : j ≤ d-1) : short f a j ≠ f (a+1) := skip_ne c h j u
  have le : lift a i+1 ≤ d := by unfold lift;split <;> omega
  have next : lift a (i+1) = lift a i + 1 := by unfold lift;split_ifs <;> omega
  rw [←s.keep _ _ (ne _ l.le) (ne _ l),short,short,next]
  unfold short;rw [next];rintro (⟨b,w⟩|⟨b,w⟩)
  · have := (c.apart (show lift a i ≤ d by omega) (show a ≤ d by omega) (by intro g;rw [g] at w;exact c.inj (a+1) (a+2) (by omega) (by omega) w)) b
    contradiction
  by_cases q : lift a i = a+2
  · rw [q] at w;exact c.inj a _ (by omega) (by omega) w.symm
  exact c.apart (by omega : lift a i ≤ d) (by omega : a+2 ≤ d) q b

lemma short_seen (v) : Seen A (short f a) (d-1) v ↔ Seen B f d v := by
  constructor
  · rintro ⟨i,l,u⟩;rw [short_value c h s i l] at u;exact ⟨_,by unfold lift;split <;> omega,u⟩
  rintro ⟨j,l,t⟩
  by_cases b : j ≤ a
  · exact ⟨j,by omega,by rw [short_value c h s _ (by omega),lift,if_pos b,t]⟩
  by_cases q : j=a+1
  · subst j;exact ⟨a,by omega,by rw [short_value c h s _ (by omega),lift,if_pos le_rfl,s.left,←s.right];exact t⟩
  exact ⟨j-1,by omega,by rw [short_value c h s _ (by omega),lift,if_neg (by omega),Nat.sub_add_cancel (by omega),t]⟩

lemma short_cord : Cord A U (short f a) (d-1) := by
  refine ⟨by omega,by rw [short_left];exact c.left,by rw [short_last h];exact c.right,?_,?_,?_,?_⟩
  · intro i j l u;exact c.inj _ _ (order a l) (by unfold lift;split <;> omega)
  · intro i l u;exact c.fresh (lift a i) (by unfold lift;split <;> omega) (by unfold lift;split <;> omega)
  · intro i l;rw [short_value c h s _ l];exact c.unit _ (by unfold lift;split <;> omega)
  intro i l u x hx left right
  have active : Active U f d x := hx.imp id short_in
  have xz : x ≠ f (a+1) := by
    rcases hx with p|⟨j,_,b,rfl⟩
    · exact fun eq => c.fresh _ (by omega) (by omega) (eq ▸ p)
    exact skip_ne c h _ b.le
  have lo : 0 < lift a i := by unfold lift;split <;> omega
  have hi : lift a i < d := by unfold lift;split <;> omega
  have eq {j} (jle : j ≤ d) (e : short f a i = f j) : lift a i = j := by
    by_contra n;exact c.apart hi.le jle n e
  rw [←s.keep _ _ (skip_ne c h i u.le) xz]
  · apply c.only _ lo hi _ active
    · by_cases q : i = a+1
      · rwa [show lift a i - 1 = a+1 by unfold lift;split <;> omega]
      unfold short at left; rwa [show lift a i - 1 = lift a (i-1) by unfold lift; split_ifs <;> omega]
    by_cases q : i = a
    · rwa [show lift a i + 1 = a+1 by unfold lift;split <;> omega]
    unfold short at right; rwa [show lift a i + 1 = lift a (i+1) by unfold lift;split_ifs <;> omega]
  rintro (⟨b,g⟩|⟨b,g⟩)
  · have := eq (by omega) b;apply right;rw [g,short,show lift a (i+1)=a+2 by unfold lift at *;split_ifs at * <;> omega]
  have := eq (by omega) b;apply left;rw [g,short,show lift a (i-1)=a by unfold lift at *;split_ifs at * <;> omega]
end
end QuiverMutation.Seven.Subdivision
