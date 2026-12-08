import Mathlib
example (K L : Type) [Field K] [Field L] [Algebra K L] [Finite L] : FiniteDimensional K L := by infer_instance
#check @Module.Finite.of_finite
#check @Multiset.le_iff_subset
#check @List.nodup_ofFn
#check @List.ofFn_succ'
#check @Multiset.add_tsub_cancel_of_le
