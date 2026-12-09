import Mathlib
example (a b : ℕ) : Nat.gcd (a + b) a = Nat.gcd a b := by
  rw [Nat.gcd_comm, Nat.gcd_add_self_right]
#check @Nat.coprime_div_gcd_div_gcd
#check @Nat.Coprime.dvd_of_dvd_mul_right
#check @Nat.div_add_mod'
#check @Nat.gcd_self_add_left
#check @Function.iterate_succ_apply'
#check @Nat.div_mul_cancel
#check @Nat.mul_div_cancel_left
example (x : Fin 3 → ℤ) : (-1 : ℤ) • x = -x := by simp
example (x : Fin 3 → ℤ) : (1 : ℤ) • x = x := by simp
