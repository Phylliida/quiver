# Journal: milestone Q2 (Tang/MainComp.lean, Tang/PairMove.lean)

## 2026-11-29 start
- Plan: MainComp: index abbrevs (Kp, Fr, Gad, Act, I6, kp/gd/mk/dr), B0, mkRow, gadP/Qf/Qg, gadRow, actBlock, frRow, M6 (match),
  16 block simp lemmas (rfl), M6_skew, M6_even, Shape (structure with fields kk/mk/dr/gd), Reach5, shape_M6.
  PairMove: generic pair-mutation lemmas (off / first / second rows), trichotomy for a wrt the pair, shape_pairMove, reach5_of_rowOrbit.
- Next: write scratch-Q2/MainCompDraft.lean, compile with lake env lean.
- MainComp draft written; compiling.
- Fixing: rcases goal order, simp lemmas with explicit Sum constructors, even_zero -> ⟨0, by simp⟩, Shape fields renamed kk/mark/data/gad.
- Error: DecidableEq (I6 K R) not synthesized in Reach5; debugging.
- Found: default synthInstance.maxSize too small for DecidableEq (I6 K R); explicit instDecidableEqSum works. Testing Fintype too.
- Explicit instance fixes it; Fintype (I6) fine. Adding instDecidableEqI6 to MainComp draft.
- MainComp draft compiles. Creating Tang/MainComp.lean and building.
- Tang/MainComp.lean builds. Writing PairMove draft (generic pair lemmas, B0/mkRow sign lemmas, shape_pairMove, reach5_of_rowOrbit).
- PairMove draft written; compiling.
- Fixing pair_off y=k case, marker rewrites, data projection (dsimp), replace push_neg by not_or.mpr.
- PairMove draft compiles. Creating Tang/PairMove.lean; targeted lake build of MainComp + PairMove.
- Build OK (446 lines total). Next: #print axioms + small #eval smoke test of M6.
- Axioms OK. Adding shape_pairMove' (other mutation order, via gmutate_comm) as blueprint says 'same holds in other order'.
- DONE 2026-11-29: MainComp.lean 216 lines, PairMove.lean ~250 lines; targeted build OK, warning-free; axioms standard.
  Deviations: Shape is a structure (fields kk/mark/data/gad; `mk` reserved); simp lemmas use explicit Sum constructors;
  explicit instance instDecidableEqI6 (default synthInstance.maxSize too small); Type* universes; separate gadRow def.
  Added shape_pairMove' (other order). Not committed.
