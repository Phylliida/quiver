# Journal Q11a (Tang/Lam.lean?, Tang/Instance.lean data part, Tang/Computability.lean first part)

- 2026-11-29: start. Checking which Tang files exist (Q5/Q6/Q8), reading §2.8.4-2.8.5, §2.5, Q4-Q6/Q8/Q9 entries.
- Data located: Kp/Fr/Gad/Act/I6 (MainComp), Tri/attach (Unfreeze), Kstar/PHyp/M7/rowOrbit_iff_mutEquiv (QuiverReduction), mT/vT/wmat/commW (Words). Reading M6, attach, M7_skew, PingPong exports.
- Coordinator committed Tang/Lam.lean (Lam, LT {k} (_rels) (u)); import it, don't redefine. Reading it.
- Writing Instance.lean (KT, ET, XT, YT, idxFr, pT, NT, eT, quiverOf, phyp_pT, quiverOf_skew, smoke test).
- Wrote Instance.lean; building deps + compiling (QuiverReduction olean?).
- Instance.lean builds. Running smoke-test #eval in scratch.
- Smoke test OK (NT=1160 for k=1, rels=[]; entry (0,4)=8198, (4,0)=-8198). Writing Computability.lean.
- Wrote Computability.lean; compiling.
- Errors: smul_mulVec_assoc name; timeouts in quiverOf_affine/primrec_quiverOf_YT (likely rfl/defeq unfolding heavy defs). Investigating.
- Restructured quiverOf_affine (congrArg₂ term, no congr) and made kappa0/kappa/quiverOf locally irreducible before primrec proof. Recompiling.
- Computability.lean compiles. Targeted build + axioms (scratch-Q11/Axioms.lean).
- DONE (2026-11-29). Instance.lean (data part) + Computability.lean (Q12 part 1) build clean.
  Axioms [propext, Classical.choice, Quot.sound] for phyp_pT, quiverOf_skew, primrec_wmat_commW,
  quiverOf_affine, primrec_quiverOf_YT. Smoke test: NT [] (k=1) = 1160; entries compute instantly.
  Pitfall: unrestricted defeq on quiverOf/kappa0/kappa can time out (whnf evaluates the matrix);
  avoid `congr` on such goals, use term-mode congrArg₂; `attribute [local irreducible]` before primrec proof.
  Remaining: isTrivial_iff_mutEquiv (needs Q9: isTrivial_iff_refl, LT_mul_inv, LT_inv_mul) and Main.lean.
