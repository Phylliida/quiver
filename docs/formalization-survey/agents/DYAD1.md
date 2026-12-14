# DYAD1 journal

## Goal
Descent `_Frame(U, weights, error).reduce()` of the dyadic-descent writeup
(`docs/dyadic-descent/src-zip/writeup/dyadic-descent.tex`, `src-zip/mutation_acyclic_dyadic.py`):
Phase 1 paper `docs/dyadic-descent/DESCENT-PROOF.md` + `descent_check.py`; Phase 2 Lean in
`lean/QuiverMutation/DyadicDescent/` (Spec.lean first, headlines in CheckAxioms.lean).
DYAD2 (decision wrapper, `DyadicDecide/`) imports my files.

## Current state
2026-12-14: DESCENT-PROOF.md §1–§5 written (draft; §6 gaps, §7 interface TODO). Spec.lean BUILDS
(DYAD2 interface verbatim: Outcome/reduceD/Chamber/SoundStmt/CompleteStmt/TerminatesStmt); EvalTest.lean
#evals match the Python regression tests. Path sent to main. Next: descent_check.py, Phase-1 message, then proofs.

## Lean file plan
Spec (done) · Int (integer crossing facts, Lemma 2.1) · Ghost (Invariant I, soundness) · Fuel (termination) ·
Gap (strict gap) · Route (route lemma, rep theory from library) · SweepValid (Lemma 5.3) · TwoSweep (J/M invariant,
Lemma 5.5) · Complete (5.6–5.8) · CheckAxioms.

## Key findings (library)
- Two-test: `Frames/Defs.lean` `IsFrame U Q L := Lᵀ * companion Q * L = U ∧ ∀ k, IsRealRoot (cartan Q) (L *ᵥ simple k)`.
  Soundness target: `IsFrame U (quiverOfGram V) L` with L = P⁻¹ D (P = final vectors in slot order, D = diag sgn w).
- Route lemma via FORMALIZED rep theory (all in library):
  `AdjDescent/ClassLevel.lean`: `exists_excSeq_of_gram` (positive real roots w/ unitriangular Euler Gram = dimv of exc. seq,
  any field k), `pos_iff_homDim_ne_zero`, `euler_and_lemma41`; `ST/Ext1.lean` `mono_or_epi` (Happel–Ringel);
  `ST/LES.lean` `extDim1_le_of_injective`, `extDim1_le_of_surjective`.
- Strict gap: `NoStuck.lean` `invW_finite` (inversion sets finite), `nostuck`, dihedral algebra there.
- Real roots: `Roots.lean` `IsRealRoot` inductive (simple reflections), `reflMat`.

## Math plan (settled)
- Integer facts (every input, given shorter()'s checks a<b, a²+b²>cab): no-bit-loss crossing ⇔ ordinary η=+1 with
  bitlength(a) < bitlength(b); division and η=-1 always lose a bit of the taller; heights never increase.
- Guard ⇒ completed ⊆ {(x,y): prio x < prio y} (prio fixed between bit losses) ⇒ ≤ C(n,2) per interval.
- Soundness: Hurwitz/triangularity invariant algebraic; real roots transported forward (R_t ⊆ R_{t+1}).
- Completeness: valid-frame invariant (positive real roots in B0-coords, |h - ψ| ≤ err); route lemma; two-sweep
  lemma (proof in doc: first repeated pair, nonorthogonal low labels never pass each other); err=1 needs ψ ⊥ rad(cartan B0)
  for the equal-rows Obstruction; endpoint permutation via diag(A⁻¹)=1 argument.

## Plan
1. DESCENT-PROOF.md (spec, soundness, termination, completeness).
2. descent_check.py.
3. Phase-1 message to main; Spec.lean; proofs.

## Log
- 2026-12-14 start; library survey done.
- Spec.lean builds, sent path. descent_check.py all pass (3 seeds × 1500). DESCENT-PROOF.md §1–§7 done.
- Phase-1 message sent (route lemma via library rep theory; asked main to object if module-free proof required).
- Phase 2 started: Int.lean next.
- Interface change (a) from main/DYAD2: Chamber has no `rad`; CompleteStmt has hyp (err ≠ 0 → φ kills ker(U+Uᵀ)). Done.
- crossD restructured: `crossD = match shorterD with ok (x,y) => crossCore st x y` (proof-friendly, same behaviour).
- BUILT: Int.lean (cross_table, cross_noloss), Ghost.lean (pair_update_unitri, realRoot_transport,
  cross_identities, string_roots, pair_roots), GhostInv.lean (GInv, ginv_init, shorterD_ok, crossCore_ok, crossD_ok),
  GhostStep.lean (crossT, crossG_ghost, ginv_swap0, ginv_cross_core). Next: Sound.lean (loop invariants + reduceD_sound).
- Sound.lean BUILT: ginv_step, ginv_sweepLoop, ginv_sweepD, nextPairD_none, ginv_reduceLoop, prio_injective, outV_eq,
  **reduceD_sound : SoundStmt** — axioms OK (CheckAxioms.lean). Main notified.
- Fuel.lean BUILT: HInv, crossG_symm, cross_mono, sweepLoop_mono, sweepD_mono, card_prio_lt, length_le_of_prio,
  nextPairD_some, mem_partners, bitsum_ge, reduceLoop_ne_none, **reduceD_terminates : TerminatesStmt** (axioms OK).
- NEXT: completeness. Files: Gap.lean (strict gap, real ψ), Route.lean (rep theory), Valid.lean (valid invariant VInv:
  GInv + positive real roots in Q0-coords + |h-ψ(T)| ≤ e), SweepValid (Lemma 5.3), TwoSweep (M/J), Complete.
