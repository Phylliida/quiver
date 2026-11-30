import QuiverMutation.Tang.PairMove
open Tang
#print axioms Tang.M6_skew
#print axioms Tang.M6_even
#print axioms Tang.shape_M6
#print axioms Tang.shape_pairMove
#print axioms Tang.reach5_of_rowOrbit
#print axioms Tang.shape_pairMove'
#eval (M6 (K := Fin 2) (R := Fin 1) !![0, 2; -2, 0] (fun _ _ => 3)) (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl (1, true)))
#eval (M6 (K := Fin 2) (R := Fin 1) !![0, 2; -2, 0] (fun _ _ => 3)) (Sum.inr (Sum.inl 0)) (Sum.inl (Sum.inr ((Sum.inl 0, Sum.inr 0), 0)))
