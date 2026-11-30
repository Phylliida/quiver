import Mathlib
open Turing PartrecToTM2

#check @Num.ofNat'_eq
#check @Nat.binaryRec'

theorem trNat_eq_bits (n : ℕ) : trNat n = n.bits.map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.map_cons, ← ih]
    simp only [trNat, ← Num.ofNat'_eq, Num.ofNat'_bit]
    cases b
    · have hn : n ≠ 0 := by intro h; simp_all
      rcases h : Num.ofNat' n with _ | p
      · rw [Num.ofNat'_eq] at h
        have h0 : ((n : Num) : ℕ) = ((0 : Num) : ℕ) := congrArg _ h
        simp at h0; exact absurd h0 hn
      · rfl
    · rcases Num.ofNat' n with _ | p <;> rfl

theorem bits_succ (n : ℕ) : (n+1).bits = ((n+1) % 2 == 1) :: ((n+1)/2).bits := by
  conv_lhs => rw [← Nat.bit_decide_mod_two_eq_one_shiftRight_one (n+1)]
  sorry

theorem primrec_bits : Primrec Nat.bits := by
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => Nat.bits n)
    (g := fun _ L => some (if L.length = 0 then [] else (L.length % 2 == 1) :: L.getD (L.length / 2) []))
    sorry sorry
  exact this.comp (Primrec.const ()) Primrec.id
