import QuiverMutation.Plane.Free.Tariff
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent
variable {n k w C d D : ℕ} {U : Mat n} {e : Device n} {φ : Fin n → ℝ} {δ : ℝ}
  {b ref b' : Basis n} {x y i j : Fin n} {reset : Bool}

lemma post (lim : Limit e φ δ k) (h : Kept U e φ b) (le : ∀ i, heights φ b i ≤ 2^k*δ)
    (size : Wide d b) {m : Act} {c : ℤ} (jump : ∀ a, m = .jump a → a ≤ 2^k)
    (acc : Accepted e φ ref b (b.perform U x y m) x y c m reset) :
    Wide (d+(k+4)) (b.perform U x y m) := by
  have low := h.reach.nn lim.ex
  have bd (z) : |ev φ (b.X z)| ≤ 2^k*δ := (abs_of_nonneg (low z)).trans_le (le z)
  have out : |ev φ ((b.perform U x y m).X y)| ≤ 2^k*δ :=
    (abs_of_nonneg (acc.dec.nn y)).trans_le ((acc.dec.le y).trans (le y))
  have mark := acc.yok
  have one := near.one (k+2)
  have zero : near (k+2) 0 := by rw [near,abs_zero];positivity
  have small : let v := m.coeffs (b.contact U x y)
               near (k+2) v.1 ∧ near (k+2) v.2.1 ∧ near (k+2) v.2.2.1 ∧ near (k+2) v.2.2.2.1 := by
    cases m with
    | sub =>
      rw [sub_y] at out mark
      exact ⟨one,zero,(lim.sub _ _ _ (h.ok x) (h.ok y) (Or.inl mark) (bd x) (bd y) out).neg,one⟩
    | flip =>
      rw [flip_y] at out mark
      rw [←neg_sub,ev_neg,abs_neg] at out
      exact ⟨one,zero,lim.sub _ _ _ (h.ok x) (h.ok y) (Or.inr mark) (bd x) (bd y) out,one.neg⟩
    | jump m =>
      have a : near k m := by rw [near,abs_of_nonneg (by positivity)];exact_mod_cast jump m rfl
      have two : near (k+1) 2 := (show near 1 2 by norm_num [near]).mono (by omega)
      have p := (a.add (near.one _)).mono (v:=k+2) (by omega)
      exact ⟨p,a.neg.mono (by omega),((a.neg.mono (by omega : k ≤ k+1)).sub two),p⟩
  obtain ⟨p,q,t,u⟩ := small
  intro i j
  simp only [Basis.perform,crossT,Function.update_apply]
  split_ifs
  · exact ((t.mul (size _ j)).add (u.mul (size _ j))).mono (by omega)
  · exact ((p.mul (size _ j)).add (q.mul (size _ j))).mono (by omega)
  · exact (size _ j).mono (by omega)

def perCross (n k C : ℕ) := (2*k+17)*C + (37*C + 5*(n*C))

namespace Fees
variable (f : Fees U e k w C) (lim : Limit e φ δ k)
include f lim
lemma cross_pay (h : Kept U e φ b) (le : ∀ i, heights φ b i ≤ 2^k*δ)
    (size : Wide d b) (dw : d ≤ w) (v : Wide w ref) (i j) :
    (e.cross U ref b i j).cost ≤ perCross n k C ∧
    ∀ reset b', (e.cross U ref b i j).val = some (reset,b') → Wide (d+(k+4)) b' := by
  have u := enlarge size dw
  obtain ⟨lo,jumps⟩ := f.propose_cost lim u le i j
  rw [Device.cross,cost_bind,val_bind]
  cases p : (e.propose b i j (b.contact U i j)).val with
  | none => simp only [cost_pure,add_zero,val_pure,reduceCtorEq,forall_const,false_implies];exact ⟨lo.trans (Nat.le_add_right ..),fun _ => trivial⟩
  | some mv =>
    obtain ⟨x,y,m⟩ := mv
    have jp (a) (eq : m = .jump a) : a ≤ 2^k := jumps x y a (eq ▸ p)
    have allowed : Allowed (2^w) (⟨x,y,m⟩ : Move n) := fun a eq =>
      (jp a eq).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) f.large).trans (by omega))
    dsimp only
    cases st : step U b ⟨x,y,m⟩ with
    | none => simp only [cost_pure,add_zero,val_pure,reduceCtorEq,forall_const,false_implies];exact ⟨lo.trans (Nat.le_add_right ..),fun _ => trivial⟩
    | some a =>
      simp only [store_eq]
      refine ⟨Nat.add_le_add lo (f.acceptance_cost u v (Bit.proposal f.room (inbox u) allowed st) _ _ _ _),?_⟩
      intro flag z success
      obtain ⟨rfl,acc⟩ := accepted lim.ex success
      rw [step] at st;split at st
      · cases st;exact post lim h le size jp acc
      · cases st

lemma walk_pay (ref : Basis n) (v : Wide w ref) (refle : ∀ i, heights φ ref i ≤ 2^k*δ) (t dir)
    (j d : ℕ) (b : Basis n) (h : Kept U e φ b) (ac : Active φ ref b) (size : Wide d b)
    (dw : d+j*(k+4) ≤ w) :
    (e.walk D U ref t dir j b).cost ≤ j*(D+perCross n k C) ∧
    ∀ reset b', (e.walk D U ref t dir j b).val = some (reset,b') → Wide (d+j*(k+4)) b' := by
  induction j generalizing d b with
  | zero =>
    refine ⟨by simp [Device.walk],?_⟩
    intro z out eq;change some (false,b) = some (z,out) at eq;cases eq;simpa using size
  | succ j ih =>
    rw [Device.walk,cost_bind,val_bind,cost_tick,Nat.succ_mul]
    rw [Nat.succ_mul] at dw ⊢
    cases nbSlot (b.order.symm t) dir with
    | none => simp;omega
    | some z =>
      obtain ⟨pay,ok⟩ := f.cross_pay lim h (fun a => (ac.le a).trans (refle a)) size (by omega) v t (b.order z)
      rw [cost_bind,val_bind]
      cases cr : (e.cross U ref b t (b.order z)).val with
      | none => simp;omega
      | some p =>
        obtain ⟨flag,next⟩ := p
        have room := ok flag next cr
        cases flag with
        | true => refine ⟨by simp;omega,?_⟩;intro a y eq;change some (true,next) = some (a,y) at eq;cases eq;exact enlarge room (by omega)
        | false =>
          have good := cross_ok lim.toModel h ac cr
          obtain ⟨u,p⟩ := ih _ _ good.kept (good.active rfl) room (by omega)
          exact ⟨by dsimp only;omega,fun a y eq => enlarge (p a y eq) (by omega)⟩
end Fees
end QuiverMutation.Plane.Free
