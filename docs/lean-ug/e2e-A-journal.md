# E2E (A) journal: computable LinN pieces for decidePolyN

Owner: helper "A" (files lean/QuiverMutation/E2E/A_*.lean, namespace QuiverMutation.E2E.A).

## 2026-11-30 session 1
- Read E2E-LINN, LINN, LIN28 blueprints. Next: read LinN/StrategyN, Batched, FinalN, EveryRun; then Costed infra
  (AccelReduce*, ExactSign/Root/Search, AccelCaps, CapsClosed, DecideWildRoot, AccelPoly, UGTest).
- Read StrategyN/Batched/Lin28 defs, AFFINE-LEAN-NOTES, Affine/SpecF. Key issue for task 1: affCont chains can be
  exponentially long (affine level > 0, ~2^b firings), so a closed-form jump is needed; the relational block also
  stops at a BIN DROP of y (FoldStep clears control), which affMacroF does not know. Plan: phantom node zeta in S
  with <y,zeta> = 1 (dual basis vector), <c,zeta> = 0, height theta = 2^b hmin, so TPos_zeta <=> h(y) <= theta.
- Coordinator: B's interface E2E/Strategy.lean compiles (GCfg, GStep, GCounted, gtrace, StepSpec, HaltSpec).
  Target: `next : GCfg n -> Option (GCfg n)` + Costed wrappers with StepSpec/HaltSpec. Reading it now.
- Design decided (task 1): phantom node in dimension n+2. vx u a b = (u, a, b); extA A = A ⊕ [[2,0],[0,0]];
  y' = (Γy, 1, 1), ζ = (0, 1, 0) (position n, in S'), dummy position n+1 = 0; extφ = (φ, θ/2, −θ/2), so
  h(y') = h(y), <y', ζ> = 2, h(ζ) = θ/2: TPos at ζ <=> h(y) <= θ. Oracle: one query on 2D•u + (a−b)•w
  (θ = ev φ w / D). Then affMacroF_spec in dim n+2 gives a legal play with h(y) > θ before each firing (TReach)
  and EndT (blocked ∨ h ≤ θ ∨ P exhausted). Files: A_Ext.lean (this), A_Fold.lean (GFoldStep chain), A_Bits.lean,
  A_Prims.lean. Since a single-step `next` cannot jump, I will provide a `jump` with JumpSpec (chain of GSteps).
- A_Ext.lean compiles (affJump, affJump_spec, cost_affJump_le, reach_back, extOracle). Next: A_Fold.lean: GPath (paths
  with >= k counted steps), AgreeOff transfer lemmas (glow/gAS/ghαS/GClean/GFoldRoot frozen while only y moves),
  gpS_fire, affCont_step (one GFoldStep affCont), affCont_chain (TReach -> GPath), cont_spec (macro + boundary
  fix firing + maximality: no affCont step from the end config).
