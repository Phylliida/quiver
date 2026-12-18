import QuiverMutation.Plane.Bit.Probe
import QuiverMutation.Plane.Divide

/-! # Exact division without an a priori interval

`Ends` is a proposition. Neither a quotient nor a bracket is passed in at
runtime. Search at 1,2,4,... and on the first miss, bisect the actual bracket.
The cost is in charged probes: a probe includes the arithmetic on its argument
if charged by the caller. -/
namespace QuiverMutation.Plane.Free
open Accel Costed Bit
abbrev Probe := ℤ → Costed Bool

def Ends (P : Probe) := ∃ i : ℕ, (P (2^i)).val = false

private theorem closer {P : Probe} (stop : Ends P) (i : ℕ)
    (le : i ≤ Nat.find stop) (hit : (P (2^i)).val = true) : i+1 ≤ Nat.find stop := by
  refine lt_of_le_of_ne le ?_
  rintro rfl
  rw [Nat.find_spec stop] at hit
  contradiction

/-- At a miss, the bracket is determined by `i` alone. The number `i`
of bisections is exactly its binary depth, not a cutoff on the quotient. -/
def double (P : Probe) (stop : Ends P) (i : ℕ) (le : i ≤ Nat.find stop) : Costed ℤ :=
  let p := P (2^i)
  if hit : p.val = true then
    let nxt := double P stop (i+1) (closer stop i le hit)
    ⟨nxt.val, p.cost + nxt.cost⟩
  else
    let bis := floorSearchC P 1 (2^i) i
    ⟨bis.val, p.cost + bis.cost⟩
termination_by Nat.find stop - i
decreasing_by have := closer stop i le hit; omega

def search (P : Probe) (stop : Ends P) := double P stop 0 (Nat.zero_le _)

variable {P : Probe} {k : ℕ}
def FloorAt (P : Probe) (k : ℕ) := ∀ m : ℤ, (P m).val = true ↔ m ≤ (k:ℤ)

lemma FloorAt.ends (ok : FloorAt P k) : Ends P := by
  refine ⟨k.size, ?_⟩
  rw [← Bool.not_eq_true, ok]
  exact not_le.mpr (by exact_mod_cast Nat.lt_size_self k)

lemma FloorAt.depth (ok : FloorAt P k) (stop : Ends P) : Nat.find stop ≤ k.size := by
  apply Nat.find_min'
  rw [← Bool.not_eq_true, ok]
  exact not_le.mpr (by exact_mod_cast Nat.lt_size_self k)

lemma double_spec (ok : FloorAt P k) (hk : 1 ≤ k) (stop : Ends P) (i : ℕ)
    (le : i ≤ Nat.find stop) {C : ℕ}
    (hc : ∀ m : ℤ, 1 ≤ m → m ≤ 2^k.size → (P m).cost ≤ C) :
    (double P stop i le).val = (k : ℤ) ∧
    (double P stop i le).cost ≤ (k.size+1-i+k.size)*C := by
  have hi := le.trans (ok.depth stop)
  have lo : (1:ℤ) ≤ 2^i := by exact one_le_pow₀ (by norm_num)
  have up : (2:ℤ)^i ≤ 2^k.size := pow_le_pow_right₀ (by norm_num) hi
  have step := hc _ lo up
  rw [double]
  dsimp only
  split
  · rename_i hit
    have z := closer stop i le hit
    have h' := double_spec ok hk stop (i+1) z hc
    have eq : k.size+1-i+k.size = 1+(k.size+1-(i+1)+k.size) := by omega
    rw [eq,add_mul,one_mul]
    exact ⟨h'.1,Nat.add_le_add step h'.2⟩
  · rename_i miss
    have m : (k:ℤ) ≤ 2^i := le_of_not_ge (fun ge => miss ((ok _).mpr ge))
    have b := cost_floorSearchC_le' P hc i 1 _ le_rfl up
    refine ⟨?_,(Nat.add_le_add step b).trans ?_⟩
    · rw [val_floorSearchC]
      exact Exact.floorSearch_log ok i 1 _ (by omega) m (by omega)
    · rw [add_comm C,← Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
termination_by Nat.find stop - i
decreasing_by omega

variable {n : ℕ} {q : Ask n} {φ : Fin n → ℝ} {x d : Vec n}
lemma test_floor (ex : ExactHeight (raw q) φ) (hd : 0 < ev φ d) (ha : ev φ d ≤ ev φ x) :
    FloorAt (test q x d) ⌊ev φ x / ev φ d⌋.toNat := by
  have h : (1:ℤ) ≤ ⌊ev φ x / ev φ d⌋ := Int.le_floor.mpr (by push_cast;exact (one_le_div hd).mpr ha)
  intro m
  rw [Int.toNat_of_nonneg (by omega)]
  exact div_test ex hd m

theorem search_spec (ok : FloorAt P k) (hk : 1 ≤ k) {stop : Ends P} {C : ℕ}
    (hc : ∀ m : ℤ, 1 ≤ m → m ≤ 2^k.size → (P m).cost ≤ C) :
    (search P stop).val = (k : ℤ) ∧ (search P stop).cost ≤ (2*k.size+1)*C := by
  simpa only [search, Nat.sub_zero, show k.size + 1 + k.size = 2*k.size+1 by omega] using
    double_spec ok hk stop 0 (Nat.zero_le _) hc

/-- Reach the quotient with no upper bound supplied, even in the type of the result. -/
def divideC (q : Ask n) (x d : Vec n) (stop : Ends (test q x d)) : Costed ℕ :=
  let u := search (test q x d) stop
  ⟨u.val.toNat,u.cost⟩

theorem divideC_spec (ex : ExactHeight (raw q) φ) (hd : 0 < ev φ d) (ha : ev φ d ≤ ev φ x)
    (stop : Ends (test q x d)) {C : ℕ}
    (hc : ∀ m : ℤ, 1 ≤ m → m ≤ 2^⌊ev φ x / ev φ d⌋.toNat.size → (q (x-m • d)).cost ≤ C) :
    (divideC q x d stop).val = ⌊ev φ x / ev φ d⌋.toNat ∧
    (divideC q x d stop).cost ≤ (2*⌊ev φ x / ev φ d⌋.toNat.size+1)*C := by
  have h : (1:ℤ) ≤ ⌊ev φ x / ev φ d⌋ := Int.le_floor.mpr (by push_cast;exact (one_le_div hd).mpr ha)
  have hv := search_spec (stop := stop) (test_floor ex hd ha) (by omega) (C := C)
    (fun m ml mu => by simp only [test,cost_bind,cost_pure,add_zero];exact hc _ ml mu)
  change (search (test q x d) stop).val.toNat = _ ∧ _
  refine ⟨by rw [hv.1,Int.toNat_natCast],?_⟩
  exact hv.2

end QuiverMutation.Plane.Free
