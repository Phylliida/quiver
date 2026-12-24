# BCOST — bit-cost theorems for the simple descents

## Goal (coordinator, 2026-12-24)
Turn the operation counts into **bit-operation** counts.
1. Design (write it here first): a bit-cost model for the costed descents. Look at the existing bill model in
   `Paper/Time/Bill.lean` (+ `CostArith`, `CostMain`) and reuse it if it fits: an arithmetic operation on operands of
   at most `B` bits costs `O(B²)` bit operations (schoolbook) — and optionally `M(B)` with fast multiplication as in
   `Paper/TimeFast/`. Two possible shapes: (a) an instrumented costed version charging per operation from the actual
   operand sizes, with value equality to the existing costed version; (b) a generic theorem "if every operand of every
   ticked operation of a `Costed` computation has ≤ B bits, its bit cost is ≤ ops·c·(B+1)²", plus a proof that the
   operands of `descendPhKLC` / `descendPhKC` (PCOST, `SimpleDesc/PhaseCostK*.lean`) are among the values bounded by
   PBITS/PBITS2 (`phaseBits_*`, `phaseBits_solve`, all ≤ `bitV s n Z`). Choose and justify.
2. PHASE first: headline bit-cost bounds on every input, e.g. `≤ C·n⁶·Z·(size s + n²Z²)²` for `descendPhKLC` at the
   standard fuels (and the n⁶Z² variant).
3. Local eviction afterwards: the same for `descendEvWKC` (LEVB3, `SimpleDesc/EvictCostW*.lean`, ≤ 2⁵²n⁴Z ops), once
   the parallel agent LBITS (`EvictBits*.lean`) delivers the bit sizes; the coordinator will relay its statements.
Files: new `SimpleDesc/PhaseBitCost*.lean` and `SimpleDesc/EvictBitCost*.lean` only (+ CheckAxioms files).
Everything else read-only.

## Current state
(not started)

## Log
