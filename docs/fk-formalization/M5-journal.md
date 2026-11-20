# M5 journal: transport endomorphisms of `ℚ(x, y)` (`FK/Transport.lean`)

## 2026-11-20 — start

Read BLUEPRINT §3/M5/M6, PROGRESS (M1–M4, notes for M5), `ClusterAlg.lean`.

Key observation before coding: the blueprint's involution construction of `exchSubst` needs
`E = exchPoly B C k` not to involve `x_k`, i.e. `B k k = 0`. For a general (non-skew) `B0` the
diagonal of `mutateSeq ks B0` can be nonzero, and then `x ↦ E/x_k` is not an involution (it is a
degree-`|b_kk|` map). `clusOf_x_ne_zero` / `clusOf_exch_ne_zero` are still TRUE for every `B0`
(transcendence argument), but the blueprint's proof covers only zero diagonals (e.g. skew `B0`).

Plan:
1. Probe Mathlib API (AddMonoidAlgebra.lift, IsLocalization.Away.lift, IsFractionRing.lift,
   and alternatively AlgebraicIndependent / transcendence-basis API for a hypothesis-free route).
2. Decide construction. Default: blueprint construction, with the masked exchange polynomial so
   that `exchSubst` is total; skew hypothesis only where `B k k = 0` is needed.
3. Write FK/Transport.lean, build, acceptance checks, PROGRESS.md.

## API probe 1 (done)

`IsLocalization.Away.lift`, `.lift_eq`, `.algebraMap_isUnit`, `IsLocalization.ringHom_ext`,
`IsLocalization.injective`, `IsLocalization.lift_injective_iff`, `AddMonoidAlgebra.lift(_single)`,
`AddMonoidAlgebra.ringHom_ext`, `IsFractionRing.lift(_algebraMap)`, `mapDomainRingHom`,
`Finsupp.mapDomain_injective`, `map_zpow₀`, `RingHom.injective` all exist with expected shapes.
Mathlib also has the transcendence-basis exchange lemma
`IsTranscendenceBasis.of_isAlgebraic_adjoin_image_compl` and `AlgebraicIndependent.option_iff`
(possible hypothesis-free route for the nonvanishing lemmas; decided to do the blueprint route first).

Decision: core construction `xkSubst k E hE0 hEk` (E ≠ 0, E free of x_k) via
`σ₀ = lift (algebraMap ∘ lmon ∘ reflK * uE^{deg_k})` into `Localization.Away E`, `σ = Away.lift`,
`σ ∘ σ = id`, `ι : Away E → Amb` injective, `IsFractionRing.lift (ι ∘ σ₀)`.
`exchSubst B C k := if B k k = 0 then xkSubst ... else RingHom.id` (total); `exchSubst_xinit`
needs `B k k = 0`; clusOf-level lemmas need `IsSkew B0` (zero diagonals along the path).
Next: probe file m5probe/P2.lean with the core construction.

## Probe P2 (done): core construction compiles

`m5probe/P2.lean`: `reflK`, `degK`, `unitE`, `monK`, `sig0`, `sig0_single`, `sig0_of_kfree`,
`sig` (Away.lift), `sig_unitE`, `sig_sig` (involution) all compile. Pitfalls: `map_finsuppSum`
is the name; use `AddMonoidAlgebra.sum_single`; `lift_single` gives a `•` whose instance does not
match `Algebra.smul_def` after simp, so state `sig0_single` with `algebraMap (single (reflK e) c)`.
Next: write lean/QuiverMutation/FK/Transport.lean directly (iota, tau0, xkSubst, exchPoly,
exchSubst, clusSubst, coefSubst, transp) and build with lake.

## 2026-11-20 — completion (orchestrator)
Agent stopped at usage limit after Transport.lean was complete. Orchestrator ran build/axiom/closure checks (all pass) and wrote the PROGRESS.md M5 section.
