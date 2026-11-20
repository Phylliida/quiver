# acyclicity.tex review journal (started 2026-11-19)

Task (user): apply the writeup notes (explainer lit review) to writeup/acyclicity.tex, build a rubric
from them, review against it, iterate a few times.
- rubric.md written (R1–R13, adapted from the video review; R12 = project honesty rule).
- Plan: round 0 = my full read + scores; edits; round 1 = cold reader agent (comprehension
  questions + rubric) — only one agent at a time besides the ST M1 agent (max 2); edits; round 2
  = second cold reader; final edits. Commit after each round (another session also edits this file;
  check git status before committing). Don't touch ST/ files.
- Round 0 notes, lines 1–410: abstract dense/jargon; 6 "main results" + Thm M, no single headline
  (R1); motivation ok (R2); first concrete example only at §3.3 after pseudocode (R3); no "why the
  obvious approach fails" (R4) — FN pair and rotations counterexample buried; status table great but
  20 rows, internal jargon ("moonshot", "audit2") (R5/R12); impl remark interrupts §3 (R7).
  CHECK: status says Thm D "modulo Theorem M" but Lean decideSimpleC_iff needs only speyerThomas —
  status may be outdated (R12). Verify in lean/README.md.
- lines 410–760: Thm A proof clean (R8 ok). §5 strong; Thm M proof well segmented (Steps 1–3),
  quadrant figure good (R6). Inconsistency: Lemma tau-shift titled "proof sketched" and Thm B /
  Prop signstable say "Assume Lemma tau-shift", while intro says it is proved (§7.x) — fix (R12).
  §5.8 axis walk: "not implemented". Lean status: Thm M arrow version tu_arrow no axioms; Thm B′
  TF.theoremBp speyerThomas only; decidability decideMA_iff/decideC_correct speyerThomas only;
  theoremB' (Thm B) needs clusterModel_exists axiom.
- lines 760–1128: §6 dense but well-segmented; good scale remark (10^1513 etc.) (R10 ok);
  "moonshot"/"audit" internal provenance in main text (R5/R7); depth bound subsection is a side
  result. Lean has a different, simpler decidability route (simple-decidability.tex) — mention.
- lines 1128–1318: §7 Theorem P fine; long implementation remarks (rem:auto, prototype paragraph,
  validation numbers) inside a theory section (R7); internal provenance ("moonshot report") in proofs.
  Example "n rotations do not suffice" is a good refutation (R4) but buried in §7.
- Round 0 scores (mine): R1 1, R2 2, R3 1, R4 1, R5 2, R6 2, R7 1, R8 3, R9 2, R10 2, R11 0, R12 1
  (outdated Lean status; tau-shift "sketched" vs "proved"), R13 pending. Backup: scratchpad/acyclicity.r0.tex.
- Round 1 edits E1–E8: abstract/thanks/headline+audience; "why not easy" (R4); example preview in
  "The idea" (R3); status table Lean column info + moonshot defined (R5/R12); tau-shift consistency;
  move impl remarks (rem:impl, rem:exactimpl, rem:auto+prototype, rem:select) to new §Implementations
  (R7); Summary subsection (R11); §3.3 Lean check of example.
- Round 1 applied + committed (23b235e); status table → longtable (it overflowed a page). 46 pp.
  My re-score after round 1: R1 2, R2 3, R3 2, R4 2, R5 2, R6 2, R7 2, R8 3, R9 2, R10 2, R11 2,
  R12 2–3. Cold reader agent launched for R13 (Part 1 comprehension Qs, Part 2 rubric + top-5 fixes).
  Not editing acyclicity.tex until the reader finishes. M11 (ST descent spike) also running.
- Reader round 1 (R13): answered Q1–Q6 mostly right; scores R1 2, R2 2, R3 1, R4 3, R5 1, R6 1, R7 1,
  R8 2, R9 2, R10 2, R11 2, R12 2. Real findings (verified): example identity C G U Gᵀ Cᵀ = U is
  vacuous (C G = −I); certificate real-root condition needs moves or a root test; status table
  contradictions (walk/bounded "not implemented" vs float walk + exact Alg 4′ implemented; Selection
  Lean status; NO row cites B); notation overload (L, Λ, χ, ℓ, u, N(φ) undefined); Thm M elementary
  form = arrow ineq + (H3) directedness.
- Round 2 plan: rank-3 step-by-step example (B=μ3μ2(1,1,3)=(11,−4,3), verified: 2 moves, C rows
  real roots, exchange = B); fix example checks; dependency box; table fixes; Thm M elementary
  remark; "The idea" stand-in + terms; notation renames (Λ→Θ, L→lg in §6.5, χ(Dyer)→Ξ, N→Inv,
  ℓ=2logρ→ϖ, u remark); UG/rank4 → appendix; §6 opener; trim history.
- Round 2 committed (2b7e618), 48 pp, clean compile. Second cold reader (fresh agent) launched with
  the same questions + "verify an example by hand" + "flag status contradictions / math errors".
  Not editing acyclicity.tex until it reports. Then round 3 edits + final scores table.
- Reader 2 (round 2 version): verified both examples by hand (all checks hold); scores R1 2, R2 2,
  R3 2, R4 3, R5 2, R6 1, R7 1, R8 2, R9 2, R10 3, R11 2, R12 2. Found a real gap: idealized
  Thm B/B′ need dovetailed loops (a non-terminating descent at a bad order can block σ*).
- Round 3 (partial, usage limit): dovetailing added to Thms B, B′ (and n+1 values of s in B′);
  intro ¶1 status made consistent; abstract runtime says what an operation is.
- TODO (left): "algorithms at a glance" table (§3.1); boxed certificate-check definition (§4);
  notation table + renames (u param vs u(X), λ orders vs functionals, S, B in proof of M, δ);
  define seed order before "The idea"; chain-theorem row "sketched" vs "formalized in full";
  Lean-name note (theoremB' = Thm B, TF.theoremBp = Thm B′); explain why the long proof of
  Thm M is kept given Remark 5.8; "few linear orders" in Thm P intro (3·2^t classes); Algorithm 5
  tests a type "none" that Spectral never returns; §6 "halt on YES instances" claim needs the same
  dovetailing caveat; provenance → one appendix.
- Resumed after usage reset: plan = review descent.md (M11), launch M2 agent, finish round-3 items.
- Round 3 completed: algorithms-at-a-glance table (§3.1); Definition "certificate check" (C1)–(C4)
  before Thm A + Remark rem:skeptic; notation table (§2); seed order named + why c^m (The idea);
  Select type none→other; §6 opener = semi-decision; Thm P intro "few" corrected (3·2^t);
  chain row honest (sketch here, Lean complete relative to cluster axioms); AxisWalk tries n+1 s;
  Lean-name note; why keep long proof of M; renames B→F in proof of M, δ→d in Prop lowerbound.
  Not done: provenance consolidated into one appendix; S overload; λ for orders (noted in table).
- Reader 3 (round-3 version): sum 26/36 (from 18 at round 0). Round 4 fixes: rank-5 ground truth
  qualified (abstract + §10), Select loops over the 2n+1 grid, cap wording in algorithms table,
  E3 explained for theoremB', Thm B status sentence, UG "proved r≤2; r=3 unaudited", lowerbound
  mutation-distance claim marked unproved, "minimal ratio" defined, "Alexander" → Coxeter-polynomial.
  Scores in scores.md. Remaining items listed there.
