import QuiverMutation.Plane.Free.Multiplier
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent
variable {n k w C : ℕ} {U : Mat n} {e : Device n} {φ : Fin n → ℝ} {δ : ℝ}
  {b ref : Basis n}

abbrev Wide (w : ℕ) (b : Basis n) := ∀ i, fits w (b.X i)
lemma enlarge {w t : ℕ} (h : Wide w b) (p : w ≤ t) : Wide t b := fun i => (h i).mono p
lemma inbox (h : Wide w b) : inBox (2^w) b := by
  simp only [inBox,decide_eq_true_eq];intro i j;rw [Int.natCast_pow];exact h i j

structure Fees (U : Mat n) (e : Device n) (k w C : ℕ) : Prop where
  room : Room U (2^w) w
  large : k ≤ w
  ask : Cheap e.q (6*w+4) C
  check : ∀ v, fits (6*w+4) v → (e.mark v).cost ≤ 9*C

namespace Fees
variable (f : Fees U e k w C) (lim : Limit e φ δ k)
include f
lemma cheap : Cheap e.q w C := fun _ h => f.ask _ (h.mono (by unfold probeW;omega))
lemma big : Room U (2^(6*w+4)) (6*w+4) :=
  ⟨f.room.nle.trans (by omega),Nat.one_le_pow _ _ (by decide),le_rfl,
    fun i j => (f.room.inp i j).mono (by omega)⟩

lemma acceptance_cost {d : Basis n} (u : Wide w b) (v : Wide w ref) (a : Wide (6*w+4) d)
    (x y : Fin n) (m : Act) (c : ℤ) :
    (e.accept ref b d x y m c).cost ≤ 37*C + 5*(n*C) := by
  have g := enlarge u (by omega : w ≤ 6*w+4)
  have t := enlarge v (by omega : w ≤ 6*w+4)
  have z := tests_cost f.big f.ask (inbox t) (inbox g) (inbox a)
  have q := (guard_pair f.big f.ask (inbox g) (inbox a) y).2
  have i := f.check _ (g x);have j := f.check _ (g y)
  have l := f.check _ (a x);have s := f.check _ (a y)
  simp only [Device.accept,Device.guard,cost_bind,cost_pure];omega

include lim
lemma jump_cost {v y : Vec n} (h : ev φ v ≤ 2^k*δ) (small : fits w v) (t : fits w y) :
    (e.jump v (y-v)).cost ≤ (2*k+14)*C ∧ ∀ a, (e.jump v (y-v)).val = some (.jump a) → a ≤ 2^k := by
  have h1 := f.cheap _ ((t.sub small).mono (by unfold probeW;omega))
  have h2 := f.cheap _ (((small.mono (by omega : w ≤ w+1)).sub (t.sub small)).mono (by unfold probeW;omega))
  have h3 := f.check _ ((t.sub small).mono (by omega))
  have kw := f.large
  rw [Device.jump];dsimp only
  split
  · rename_i ok
    have pos := sign_eq_one_iff.mp ((lim.ex _).symm.trans ok.1)
    have low := lim.gap _ ok.2.2 pos
    have bound : ⌊ev φ v / ev φ (y-v)⌋.toNat ≤ 2^k := by
      rw [Int.toNat_le]
      have z : (⌊ev φ v / ev φ (y-v)⌋:ℝ) ≤ 2^k := (Int.floor_le _).trans
        ((div_le_iff₀ pos).mpr (h.trans (mul_le_mul_of_nonneg_left low (by positivity))))
      exact_mod_cast z
    have sb := SelC.size_le_of_le_two_pow bound
    obtain ⟨eq,le⟩ := divideC_spec (q:=e.q) lim.ex pos ((lim.ex.sub _ _).mp ok.2.1)
      (e.ends v (y-v) ok.1 ok.2.1) (C:=C) (fun m ml mu => f.cheap _ (divArg f.room small t ml (by
        have a : (2:ℤ)^⌊ev φ v / ev φ (y-v)⌋.toNat.size ≤ 2^(w+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at a;push_cast;omega)))
    constructor
    · dsimp only;have z := le.trans (Nat.mul_le_mul_right C (by omega : 2*⌊ev φ v / ev φ (y-v)⌋.toNat.size+1 ≤ 2*k+3))
      rw [Nat.add_mul] at z;rw [Nat.add_mul];omega
    · intro a p;dsimp only at p;cases p;rw [eq];exact bound
  · simp only [Nat.add_mul,reduceCtorEq];constructor
    · omega
    · simp

lemma propose_cost (u : Wide w b) (le : ∀ i, heights φ b i ≤ 2^k*δ) (i j : Fin n) :
    (e.propose b i j (b.contact U i j)).cost ≤ (2*k+17)*C ∧
    ∀ x y a, (e.propose b i j (b.contact U i j)).val = some ⟨x,y,.jump a⟩ → a ≤ 2^k := by
  have sc := small_cost f.room (inbox u) f.cheap (b.contact U i j) i j
  have p := contact f.room (inbox u) i j
  rw [Device.propose];split
  · simp
  split
  · simp
  rw [cost_bind,val_bind]
  cases (smallC e.q b (b.contact U i j) i j).val with
  | none => simp [cost_pure,Nat.add_mul];omega
  | some z =>
    obtain ⟨x,y⟩ := z
    have a := f.cheap _ (((u y).mono (by omega : w ≤ 5*w+1+w)).sub ((u x).smul p) |>.mono (by unfold probeW;omega))
    obtain ⟨s,t⟩ := f.jump_cost lim (le x) (u x) (u y)
    rw [Nat.add_mul] at s
    simp only [cost_bind,cost_pure,add_zero,val_bind,val_pure,Device.action,Nat.add_mul]
    split_ifs <;> simp only [cost_pure,val_pure,Option.map_some,Option.some.injEq,Move.mk.injEq,reduceCtorEq,Option.map_eq_some_iff] <;>
      constructor <;> first | omega | simp
    exact fun _ _ b h _ _ => t b h
end Fees
end QuiverMutation.Plane.Free
