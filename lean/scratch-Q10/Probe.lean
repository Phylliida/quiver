import Mathlib
open Encodable
theorem encode_int_eq (z : ℤ) : encode z = encode (Equiv.intEquivNatSumNat z) := by
  cases z with
  | ofNat n =>
    show Equiv.intEquivNat (Int.ofNat n) = _
    simp [Equiv.intEquivNat, Equiv.natSumNatEquivNat_apply, Equiv.intEquivNatSumNat, Encodable.encode_inl]
  | negSucc n =>
    show Equiv.intEquivNat (Int.negSucc n) = _
    simp [Equiv.intEquivNat, Equiv.natSumNatEquivNat_apply, Equiv.intEquivNatSumNat, Encodable.encode_inr]
#check @List.sum_ofFn
#check @List.ofFn_eq_map
#check @List.sum_eq_foldl
#check @List.foldl_eq_foldr
#check @Int.toNat_eq_max
#check @Primrec.sum_inl
#check @Primrec.list_ofFn
#check @List.finRange
#check @Primrec.list_finRange
