import QuiverMutation.Exec.TPLib
open Exec
-- pair (fst x) (snd x) naive vs shared
#eval csize (E.compile (.pair (.fst (.var 0)) (.snd (.var 0))))
#eval csize (E.compile (.letU (.var 0) (.pair (.var 0) (.var 1))))
-- decoder-like: for m: (m%2, (m/2)%2, unpair (m/4)) pushed as 4 cells via one let chain
-- letD m: env1 = b0 :: q :: env ; letD q: env2 = b1 :: q' :: b0 :: q :: env; letU q': env3 = x :: y :: b1 :: q' :: b0 :: ...
#eval csize (E.compile (.letD (.var 0) (.letD (.var 1) (.letU (.var 1) (.var 0)))))
#eval csize (stackOp 1 [.const 0])
#eval csize (E.compile (.ifz (.var 0) (.var 1) (.var 2)))
#print axioms Exec.E.compile_eval
