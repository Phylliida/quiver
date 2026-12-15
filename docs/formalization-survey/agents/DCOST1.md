# DCOST1 journal

## Goal
Lean-verified cost bound for the dyadic descent `reduceD` (DyadicDescent/Spec.lean):
1. `reduceDC : Mat n → (Fin n → ℤ) → ℕ → Costed (Outcome n)` mirroring `reduceD`, `val_reduceDC`.
2. `cost_reduceDC_le`: cost ≤ K·(n+1)^5·(Zw w + 1) on every input (err does not enter: unit cost).
3. Bit-size bounds on all integers in the run.
Files: lean/QuiverMutation/DyadicDescent/Cost*.lean; headlines in CostCheckAxioms.lean.
First deliverable: CostSpec.lean (def + val lemma + CostStmt Prop), then message main.

## Current state — HANDOFF (2026-12-14, paused by user)
**No Lean file written yet.** Only reading + design done (below). Next step: write `DyadicDescent/CostSpec.lean`.

### Library facts found (reuse; do not reprove)
- `Costed`, `tick`, `val_bind/cost_bind/...` simp lemmas: `QuiverMutation/DecideCost.lean` (namespace QuiverMutation).
- Fuel.lean: `HInv st` (0 ≤ e < h, G symmetric), `HInv.init`, `HInv.swap`, `bitsum st = Σ bitLen (h i)`,
  `cross_mono` (HInv kept, order kept, heights ≤, flag false ⇒ bitLens equal, flag true ⇒ bitsum drops),
  `sweepLoop_mono`, `sweepD_mono`, `length_le_of_prio`, `nextPairD_some`, `mem_partners`, `bitsum_ge`,
  `prio_eq_of`, `bitsum_eq_of`, `bitsum_le_of`; `reduceLoop_ne_none` (template for the loop induction with
  invariants HInv, comp.Nodup, comp prio-increasing ⇒ comp.length ≤ K = n(n-1)/2).
- GhostInv.lean: `initD_ok`, `shorterD_ok` (gap e x + e y < h y - h x, c·a·b < a²+b²), `crossCore_ok`
  (explicit p q r s ct, hx = p a + q b, …), `crossD_ok`. Int.lean: `bitLen_mono`, `bitLen_pos`, `bitLen_bounds`,
  `bitLen_lt_of_two_mul_le`. Sound.lean: `prio_injective`.
- Precedents: DecideCost header (unit cost; `tick k` next to ≤ k naive steps, data-dependent k allowed e.g.
  SelectCost `tick (nodeC …)`); LinAlg/Cost.lean is a *bit-cost* model (not ours).

### Design (decided)
Pattern: non-loop pieces = `tick k >>= fun _ => pure (original function)` (val lemmas trivial); the
sweep loop and reduce loop are monadic recursions mirroring `sweepLoop`/`reduceLoop` (val by induction on k/fuel).
**Honest bitLen / division in unit-cost RAM:** implementation caches L_l = bitLen h_l per label plus a table
2^0..2^Zw (built at init by doubling, Σ(2·bitLen wᵢ+2) steps). Then prio is a free read; bit-loss test
`bitLen hx < bitLen a` ⇔ `hx < 2^(L_x−1)` (hx ≥ 0): 1 comparison; after a bit loss L is lowered one by one:
2(L_x − bitLen hx) + 2(L_y − bitLen hy) + 2 steps (valid since heights never increase, `cross_mono`).
Division k = a/(b−a) (only c=2 ∧ b<2a): doubling d·2^j ≤ a then binary search: ≤ 8·bitLen k + 8 steps.
Tick amounts (generous, document counts in docstrings):
- `selTick n = 4*(n+2)^2` (nextPairD: 3n²+12n); membership in comp: `2*comp.length + 2`;
- `shorterTick n = n + 24`; `coeffTick a b c = if c = 2 ∧ b < 2*a then 8*bitLen (a/(b-a)) + 20 else 12`;
- crossCore arithmetic (ex, ey, hx, hy, test) 20; on success: row update `12*n + 4`, bit-loss test 5,
  if flag: cache update `2*(bitLen a - bitLen hx) + 2*(bitLen b - bitLen hy) + 2`;
- sweep step 8; sweepD prep shorterTick + 4; init `4n² + 6n + 2 + Σᵢ(2·bitLen(w i)+2)`; outV `2*n*n`.
- `reduceDC U w err := tick initTick >>= match initD … | ok st => reduceLoopC (fuelD w) st [] >>= …`
  (fuel `none` ⇒ `.obstruct`, cost 0 extra). `Zw w := Finset.univ.sup fun i => bitLen (w i)`.
**Amortization (key lemma to prove):** division case, d = b−a ≥ 1, hx = a − k d < d, hy = d − hx ≤ d:
`bitLen k ≤ (bitLen a − bitLen hx) + (bitLen b − bitLen hy) + 1` (from bitLen k + bitLen d ≤ bitLen(kd)+1 ≤
bitLen a + 1). Hence successful crossing cost ≤ 13n + 83 + 10·(bitsum st − bitsum st2); error crossing
≤ n + 64 + 8·bitsum st (k ≤ a). bitsum drop = (bitLen a − bitLen hx)+(bitLen b − bitLen hy) via `Finset.sum_eq_add`.
Potential lemmas: sweepLoopC: `cost + 10·bs(result) ≤ k·(13n+91) + 10·bitsum st` (bs = bitsum of final state,
0 on error); reduceLoopC (invariants as in `reduceLoop_ne_none`): `cost + 10·bs ≤ fuel·(per-iter) + 10·bitsum st`,
per-iter = selTick + 2K+2 + shorterTick + 4 + n·(13n+91) = O(n²). fuelD w ≤ (1+n·Zw)(n²/2+1)+1 ⇒ O(n⁵(Zw+1)).
**Bits (part 3, crude, true):** heights ≤ max|wᵢ| (bitLen ≤ Zw), 0 ≤ e < h, k ≤ a; c < a/b + b/a ≤ H+1 (shorterD_ok),
so each crossing multiplies the max |G| by ≤ 2H+5: bits(G) ≤ bits(2·max|U|) + #crossings·(Zw+3),
#crossings ≤ (n−1)·fuelD w.

## Plan
1. CostSpec.lean: tick defs, crossDC/sweepLoopC/sweepDC/reduceLoopC/reduceDC, val lemmas, `CostStmt`; build; message main.
2. CostBound.lean: amortization lemma, crossing/sweep/loop potential lemmas, `cost_reduceDC_le`.
3. CostBits.lean; CostCheckAxioms.lean.

## Log
- 2026-12-14: read COMMON, DecideCost header, Spec.lean, Fuel.lean, LinAlg/Cost precedents; design above. Paused by user before writing Lean.
