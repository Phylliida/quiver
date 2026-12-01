# Small-cancellation blueprint journal

## 2026-11-30 start
- Task: BLUEPRINT-SC.md (no Lean). Step 1: read README stub + prover logs (collatz quiver.txt 765-806, 1013-1200).
- read collatz quiver.txt 700-830 and 1013-1250
- study Tang pipeline: isTrivial_iff_reflP, WordsNP T1 list, Membership
- Read Tang pipeline: MembershipNP (isTrivial_iff_mem_NP: (⟹) substituted relators central in F/N via θ(qR)qR;
  (⟸) permutation rep χ on Bool×G with generators ↦ involutions), MembershipN generic layer (TsetL/NsubL/MsubL,
  HasGens, theta inverts generators of F(Gen k)).
- Audit idea: in J-route, N ⊆ ker(F₂ → J/⟨⟨R'⟩⟩_J) automatically (θ = conj by t0); need K = G*⟨x⟩ ↪ J/⟨⟨R'⟩⟩.
  Window certificate: pieces ≤ 18 (≥19 ⇒ 17 interior full syllables ⇒ same relator & position ⇒ same first syllable).
- Next: grep improved-gadget logs for 3r+3 / congruence extension / rank-two.
- web search: LS V.9 statements; formalizations of small cancellation / van Kampen diagrams
- grep Mathlib for CoprodI/PushoutI/planar/Euler characteristic/combinatorial map
- check KLR presentation size; then python window-certificate experiment
- write docs/small-cancellation/window_experiment.py (random + greedy window certificates)
- run window_experiment.py
- read refl_iff_mutEquivSC2m hypotheses, FrameHyp, vTP_mod4/LTP_mod4
- extend experiment: wildcard (★) windows containing the K-syllable
- entry-size estimate for J-route Collatz normals (python, scratchpad)
- Experiment results: random 6 words n=108 L=17 pass 5% (prover plausible); greedy finds certificates down to
  n=66 (L=10) for W=6, n=54 (L=8) for W=4, incl. wildcard K-windows. Entry sizes (U=[1 4;0 1], V=[1 0;4 1]):
  n=108: normals 507 digits, max |bil| 720, target n=3 unary ~1727; n=66: 350/483/~1171. Span holds.
- Audit conclusions: argument correct; needed: K=G*<x> ↪ J/<<R'>>_J (LS Cor V.9.4 over C2*C2*C2*K);
  flags: piece bound 18 not 17 (harmless), K-symbol windows (wildcard), span via relator normal, Even m (r odd),
  rank-2 generic layer, Tietze iso, nontrivial K-generators. Option B (Gen 0, x genuine): 4(r+1), reuses layer.
- Writing BLUEPRINT-SC.md now.
- polish blueprint (citation precision, nontriviality wording, letters); update README stub

## 2026-11-30 — blueprint done
- docs/small-cancellation/BLUEPRINT-SC.md (443 lines): §0 go/no-go, §1 audit (Theorem J, flags, variant B, why no
  Britton route), §2 SC theorem + proof outline + diagram-model comparison (recommend combinatorial maps with Euler
  invariant, singular disc diagrams, minimal-area reduction), §3 Mathlib inventory, §4 Lemma W + checker + lengths +
  entry sizes, §5 milestones (11–21k lines; gate = free-group Greendlinger), §6 experiment, §7 references.
- docs/small-cancellation/window_experiment.py (python3 -I, ~2 s). README stub: pointer appended.
