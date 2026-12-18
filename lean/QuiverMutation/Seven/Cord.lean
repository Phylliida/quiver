import QuiverMutation.Seven.Obstructions

/-! # Cords in induced subquivers

A cord joins two vertices of a protected set by a path of unit edges with
at least one new interior vertex. The old edge between the ends, if any,
is left in place. Outside the selected vertices no assumption is made. -/
namespace QuiverMutation.Seven
variable {n : ℕ} {B : Mat n} {V : Set (Fin n)} {f : ℕ → Fin n} {d : ℕ}

/-- Signed labels seen when traversing the path. -/
def Seen (B : Mat n) (f : ℕ → Fin n) (d : ℕ) (s : ℤ) :=
  ∃ i, i < d ∧ B (f i) (f (i+1)) = s

/-- Vertices selected in addition to `V`. -/
def Inside (f : ℕ → Fin n) (d : ℕ) (x : Fin n) := ∃ i, 0 < i ∧ i < d ∧ f i = x

def Active (V : Set (Fin n)) (f : ℕ → Fin n) (d : ℕ) (x : Fin n) := x ∈ V ∨ Inside f d x

structure Cord (B : Mat n) (V : Set (Fin n)) (f : ℕ → Fin n) (d : ℕ) : Prop where
  len : 2 ≤ d
  left : f 0 ∈ V
  right : f d ∈ V
  inj : ∀ i j, i < j → j ≤ d → f i ≠ f j
  fresh : ∀ i, 0 < i → i < d → f i ∉ V
  unit : ∀ i, i < d → |B (f i) (f (i+1))| = 1
  only : ∀ i, 0 < i → i < d → ∀ x, Active V f d x → x ≠ f (i-1) → x ≠ f (i+1) → B (f i) x = 0

lemma unchanged {i j k : Fin n} (ik : i ≠ k) (jk : j ≠ k)
    (z : B i k = 0 ∨ B k j = 0) : mutate k B i j = B i j := by
  rcases z with h|h <;> simp [mutate,ik,jk,h,QuiverMutation.pos]

lemma isUnit_sign {x : ℤ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e] at h;omega
  · rw [abs_of_nonpos e] at h;omega

namespace Cord
variable (a : Cord B V f d)
include a
lemma atPath (i : ℕ) (h : i ≤ d) : Active V f d (f i) := by
  by_cases hi : i = 0
  · subst i; exact .inl a.left
  rcases h.lt_or_eq with l|l
  · exact .inr ⟨i,by omega,l,rfl⟩
  · rw [l];exact .inl a.right

lemma apart {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (ne : i ≠ j) : f i ≠ f j := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact a.inj i j h hj
  · exact (a.inj j i h hi).symm

lemma active_eq {x} (h : Active V f d x) {i : ℕ} (hi : 0 < i) (id : i < d)
    (u : x ≠ f (i-1)) (v : x ≠ f (i+1)) : B (f i) x = 0 := a.only _ hi id _ h u v

section Flip
variable {i : ℕ} (sk : IsSkew B) (lo : 0 < i) (hi : i < d)
  (turn : B (f (i-1)) (f i) = -B (f i) (f (i+1)))
include sk lo hi turn

/-- A turn is a source or sink *on the selected set*. -/
lemma flip_off {x y} (hx : Active V f d x) (hy : Active V f d y)
    (u : x ≠ f i) (v : y ≠ f i) : mutate (f i) B x y = B x y := by
  have incident (j) (h : Active V f d j) : B (f i) j = 0 ∨ B (f i) j = B (f i) (f (i+1)) := by
    by_cases p : j = f (i-1)
    · right;rw [p,sk,turn,neg_neg]
    by_cases q : j = f (i+1)
    · exact .inr (by rw [q])
    exact .inl (a.only i lo hi _ h p q)
  rcases incident x hx with r|r
  · exact unchanged u v (.inl (by rw [sk,r,neg_zero]))
  rcases incident y hy with s|s
  · exact unchanged u v (.inr s)
  rw [mutate,if_neg (not_or_intro u v),sk (f i) x,r,s,neg_neg];ring

lemma flip : Cord (mutate (f i) B) V f d := by
  refine ⟨a.len,a.left,a.right,a.inj,a.fresh,?_,?_⟩
  · intro j hj
    by_cases e : f j = f i
    · rw [e,mutate_apply_k_left,abs_neg,←e];exact a.unit _ hj
    by_cases g : f (j+1) = f i
    · rw [g,mutate_apply_k_right,abs_neg,←g];exact a.unit _ hj
    rw [a.flip_off sk lo hi turn (a.atPath _ hj.le) (a.atPath _ hj) e g];exact a.unit _ hj
  · intro j l h x hx u v
    have z := a.only j l h x hx u v
    by_cases e : f j = f i
    · rw [e,mutate_apply_k_left,←e,z,neg_zero]
    by_cases g : x = f i
    · rw [g,mutate_apply_k_right,←g,z,neg_zero]
    rw [a.flip_off sk lo hi turn (a.atPath _ h.le) hx e g,z]

/-- A turn exchanges the two adjacent signs. -/
lemma flip_seen (s : ℤ) : Seen (mutate (f i) B) f d s ↔ Seen B f d s := by
  have prev : i-1+1 = i := by omega
  have left : mutate (f i) B (f (i-1)) (f i) = B (f i) (f (i+1)) := by
    rw [mutate_apply_k_right,turn,neg_neg]
  have right : mutate (f i) B (f i) (f (i+1)) = B (f (i-1)) (f i) := by
    rw [mutate_apply_k_left,turn]
  have away (j) (h : j < d) (l : j ≠ i-1) (r : j ≠ i) :=
    a.flip_off sk lo hi turn (a.atPath j h.le) (a.atPath (j+1) h)
      (a.apart h.le hi.le r) (a.apart h hi.le (by omega))
  constructor
  · rintro ⟨j,h,e⟩
    by_cases l : j = i-1
    · rw [l,prev,left] at e;exact ⟨i,hi,e⟩
    by_cases r : j = i
    · rw [r,right] at e; exact ⟨i-1,by omega,by rwa [prev]⟩
    exact ⟨j,h,(away j h l r).symm.trans e⟩
  · rintro ⟨j,h,e⟩
    by_cases l : j = i-1
    · rw [l,prev] at e;exact ⟨i,hi,right.trans e⟩
    by_cases r : j = i
    · rw [r] at e; exact ⟨i-1,by omega,by rw [prev,left];exact e⟩
    exact ⟨j,h,(away j h l r).trans e⟩

lemma flip_base {x y} (hx : x ∈ V) (hy : y ∈ V) : mutate (f i) B x y = B x y :=
  a.flip_off sk lo hi turn (.inl hx) (.inl hy) (fun e => a.fresh i lo hi (e ▸ hx))
    (fun e => a.fresh i lo hi (e ▸ hy))
end Flip
end Cord
end QuiverMutation.Seven
