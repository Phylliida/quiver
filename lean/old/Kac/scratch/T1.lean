import Mathlib
variable (p : ℕ) [Fact p.Prime]
#synth CharP (AlgebraicClosure (ZMod p)) p
#synth PerfectRing (AlgebraicClosure (ZMod p)) p
#synth Algebra.IsAlgebraic (ZMod p) (AlgebraicClosure (ZMod p))
#check @IntermediateField.adjoin.finiteDimensional
#check @FiniteField.pow_card
#check @Module.card_eq_pow_finrank
#check @RingHom.eqLocusField
#check @linearIndependent_monoidHom
#check @IsAlgClosed.splits
