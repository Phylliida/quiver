# Explainer video: deciding mutation-acyclicity — journal

## Current state (2026-11-11)
- Request: explainer video of the mutation-acyclicity algorithm + detailed proof description; audience knows quiver mutation, little else; "have fun"; follow lit-review guidelines (~/math/math-explainer-litreview/what-makes-a-good-math-explainer-video.md).
- Tools available via nix: manim 0.22.1, piper-tts 1.8.0, texliveMedium, ffmpeg (system).
- Step 1: read writeup/acyclicity.tex + docs/audit-theorem-M.md + mutation_acyclic.py to understand algorithm/proof.

## Plan
1. Understand math (writeup) -> notes here.
2. Script (concrete first, misconception, pauses, honest about what's proven) -> video/script.md
3. Storyboard -> scenes list
4. Manim scenes (video/scenes.py), TTS narration (piper), captions (srt), assemble with ffmpeg.
5. Review frames, fix, final render.

## Log
- Read writeup lines 1-400: setup (companion U(B,σ) upper unitriangular, U_ab=-b_{σa σb}; Coxeter c=-U^{-1}U^T; Speyer–Thomas c-vector criterion (roots, ≤0 pairing same sign, product of reflections = Coxeter elt); Perron functionals p,q from Coxeter eigenvectors; u=p/q, u(τX)=ρ²u(X); Algorithm: for each order σ: spectral (ρ>1 simple dominant), sign test, descent toward φ_s = sλ+ + s^{-1}λ- (greedy reflections γi -> γi - (γi,γj)γj), if obtuse & triangular Gram -> acyclic Q_Γ, certify via c^m e_k sign-coherent + StOk. Example rank 4 B=(0,7,-110,-5,79,-379) YES at σ=(1,3,2,4). FN pair Q=(1,2,-2,0,-2,2) NO, Q'=(-1,2,0,0,-2,-2) YES.
- Read writeup 400-780: soundness proof (ST criterion 3 conditions + NZ formula gives B back); completeness: seed orders & transport L; axis φ_u=uq-p; Theorem M proof = violation amplification (v<=Ω bounded, each step v -> ≥ρ²v) using Kronecker lemma (quadrant picture ψ=(p,q)) + cone triangle + τ shift; slices/sections; Cor: every axis chamber is a slice chamber; no-stuck lemma (rank-2 dihedral cone + Dyer); descent at seed order lands at slice simple roots; τ-shift lemma sketched; axis walk avoids it.
- IDEA: rank-3 hyperbolic picture: chambers = triangles in hyperbolic disk, Coxeter element = translation along axis geodesic through y+,y- (isotropic eigenvectors on boundary). Use for visuals. Key subtlety: W preserves symmetric form only; χ (orientation) preserved only by c; axis chambers special (Thm M).
- Draft structure: hook (rank-4 example + FN pair) / misconception (search can't say NO; invariants (congruence) fail on FN pair) / companion U / reflections & Coxeter element / axis & descent / certificate (soundness) / completeness (seed order, strip, u, Thm M amplification, no-stuck, Dyer) / decidability bound / status honesty.
- Plan: checkpoint with user = script + one sample rendered scene (promised script approval).
- Rank-3 example (video/tools/trace3.py): Q0=(2,2,2) acyclic, mu2,mu1,mu3,mu2 -> B=(b12,b13,b23)=(58,-574,10) (cycle 1->2->3->1 weights 58,10,574; Markov const 20>4). decide: YES at order (1,2,3), s=1.37, rho=9+4sqrt5≈17.944, 4 descent steps:
  start (-e1,-e2,e3); step (γ3 -= 10γ2) ; (γ1 -= 6γ3); (γ2 -= 2γ1); (γ3 -= 2γ2) -> Γ rows [-1,-60,-6],[2,119,12],[-4,-228,-23], sym Gram = (2,2,2) pattern -> acyclic (2,2,2). certificate C=[[12,6,1],[1,0,2],[-12,-1,-20]], m=0, signs (+,+,-).
- VISUAL IDEA: (2,2,2) Coxeter group = ideal triangle reflection group = Farey tessellation of H^2. Coxeter element = hyperbolic translation along axis geodesic between boundary points y+,y-. Draw in Poincaré disk. Color chambers by whether χ-Gram triangular (check off-axis ones fail).
- Setup: nix shell nixpkgs#manim nixpkgs#texliveMedium nixpkgs#piper-tts; voice model from huggingface rhasspy/piper-voices.
- Facts verified (tools/facts.py): reverse path from B: mu2,mu3,mu1,mu4,mu2 -> (0,7,-110,5,-79,16),(0,-7,2,-5,1,-16),(0,7,-2,-5,1,-2),(-2,7,2,-3,-1,2),(2,1,0,3,1,2) acyclic. decide(B) YES order (1,3,2,4) 0.08s, Q_Γ=(1,2,3,0,2,1), C=[[7,1,0,2],[24,0,5,5],[-5,0,-1,-1],[0,-2,-1,-4]] signs ++--, m=0.
  FN: Q=(1,2,-2,0,-2,2) NO (24 orders: 22 fail sign test, 2 rejected); Q'=(-1,2,0,0,-2,-2) is itself ACYCLIC.
- hyper3: 1534 chambers (BFS depth 9), only 19 have triangular chi-Gram; they form the chain along the axis (on_axis False for depth>=6 is just axis sampling range).
- Next: write video/script.md (beats N[id]), then sample scene + TTS, then checkpoint with user.
- Wrote video/script.md (6 chapters, beats N[id]). Voices downloaded (video/voices: lessac-high, ryan-high, alan-medium). Piper needs `env -u LD_LIBRARY_PATH`. Manim 0.22.1 OK in nix shell.
- Next: sample scene (hyperbolic disk: tessellation, golden axis chambers, axis, conveyor) with TTS for beats disk1/disk2/tempt1/tempt2/axis1; then checkpoint with user.
- c acts on disk as GLIDE reflection (det c = -1): translation by log rho + reflection across axis (verified: tools/disk_norm.py, 16/19 gold images found, rest outside patch). Script axis1 updated ("footprints").
- data/disk_norm.json: Mobius normalization a, rot (axis -> real diameter, y- -> -1, y+ -> +1).
- Data regenerated at BFS depth 12 (12286 chambers, 25 gold, 24573 walls); narration counts use depth<=9 patch (1534 / 19).
- Wrote scenes/common.py (palette, Narrated.say/until/pause_card, Disk geometry) and scenes/disk.py (DiskScene: beats disk1, disk2, tempt1(+pause), tempt2, axis1 (glide), axis2). Rendering -ql in background -> video/media, log video/media_disk_ql.log.
- DiskScene reviewed at 480p (review/sheet3.png): layout fixed (panel() helper), gold chain separated, glide marker = c^{-1}(fundamental) slides into centre. Pause card moved. User note: Lean proof in progress — don't mention it.
- Rendering DiskScene at 720p30 (-qm) for the checkpoint sample.
- CHECKPOINT (2026-11-11 ~19:00): sample video/sample_hyperbolic_axis.mp4 (720p, 94 s, beats disk1..axis2) + script.md sent to user for approval. Voice samples video/voice_sample_{lessac,ryan,alan}.wav.
- Git: concurrent Lean session commits with add -A swept video/voices (~300MB onnx) into history (commit 8ba154c etc.); I untracked video/{voices,audio,data,review} going forward; .git now 307MB; did NOT rewrite history (concurrent session) — told user.
- NEXT after approval: TTS all beats; scenes for ch1 (hook, twins, roadmap), ch2 (c-vectors, ST, receipt), ch3 (companion, key fact, moves, [disk done], descent in disk), ch4 (strip, pq-plane, cutoff, Thm M proof, stuck, walk), ch5 halt, ch6 status/recap; concat + srt.
- 2026-11-11 ~19:05 User approved: finish whole video in 1-2 h (lessac voice, length as is). Then iterate.
- Plan: TTS all beats (bg), scenes ch1..ch6 in scenes/ch*.py, render -ql review, then final 1080p30, concat + srt.
- User asked: explain WHY correct and why ALWAYS halts with YES/NO. Rewrote ch5 into halt1..halt5 (bounded loops: n! orders, trace-bound candidates, 2n+1 s-values with n+1 delta-good, descent bound via h* lower bound on simple-root heights + finitely many roots below H0, walk n+1 chambers, certificate window m*; caps proved sufficient at seed order, aborting elsewhere harmless -> never UNKNOWN). alg2 now states soundness/completeness/halting; recap1 updated.
- ~19:45 all scene files written: ch1 (Title Hook Twins Roadmap), ch2 (CVectors SpeyerThomas Receipt), ch3 (Companion KeyFact Moves Descent Algorithm), disk (DiskScene), ch4 (Miss Strip TheoremM ProofM Stuck Walk), ch56 (Halt Status Recap EndCard). render.sh QUALITY file scenes (per-scene media dirs mediadirs/<Scene>, logs/). sheet.sh for contact sheets.
- Fixed: arrow morph glitches (crossfade on direction change), weights white, M() x1.2, color meanings (gold=acyclic/good, teal/coral only for c-vector signs), receipt/companion layouts.
- ~20:15 all scenes reviewed at 480p (review/*.png); fixed overlaps in ProofM/Stuck/Moves/Strip/Halt/Status. Launched FINAL 1080p30 renders of all 29 scenes (render.sh final -> mediadirs/<Scene>/videos/<mod>/1080p30/). Then: python3 assemble.py 1080p30 out.mp4 (writes .srt from timing/*.json).
- ~20:35 DONE: video/quiver_acyclicity_explainer.mp4 (18:35, 1080p30, h264+aac, loudnorm -16 LUFS, soft English subtitle track) + .srt (346 cues). Final QA: contact sheet review/final_sheet.png; only silences >3.5 s are title (7 s) and end card.
- Iteration ideas: real voice recording (timed script = script.md beats), trim title silence, more rank-4 content, check name pronunciations (Speyer, Brustle, Nakanishi, Zelevinsky) by ear.

## Iteration 2 (user: "more detailed in some places")
- Plan: add beats key1b (why Gram=U: exceptional seq diag 1 / below 0 / above -b), Soundness scene snd1-5 (Theorem A proof on the example), miss1b (transport L: U->chi0, c->Phi, axis->axis), cut1b (phi_u(X)=q(X)(u-u(X)), regular p<0<q), cut2b (section -> tilting -> Q_Sigma acyclic, simple roots), Toolkit scene tool1-3 (objects/shift/triangles, tau+Serre+directed+degrees 0,1, quadrant signs + homclosure), ProofM rewrite pf2 (levels lemma), pf4a (max k, exceptional pair via Serre), pf4b (Kronecker lemma details), pf5 (cone, homclosure, regular case, rotation), pf6 (connecting map, Serre, ratio rho^2 v); stuck1/stuck1b (alpha>=2; alpha=2 isotropic same height; alpha>=3 cone+Dyer); walk1b (Q1 with axis fundamental chamber, period representatives, c^m); halt3 + Liouville sentence.
- Iteration 2 scenes written & reviewed at 480p; launched final 1080p renders of KeyFact Soundness Miss Strip Toolkit ProofM Stuck Walk Halt. assemble.py ORDER now includes Soundness (after Descent) and Toolkit (after TheoremM).
- BUG found: Manim (manager.add_sound) drops sounds while skip_animations is set, which happens after a CACHED animation -> random missing narration beats (cut1 in Strip, pq1 in a ql render). Fix: render.sh now passes --disable_caching. Re-rendering ALL scenes final.
- ~22:10 Iteration 2 DONE: video/quiver_acyclicity_explainer.mp4 now 26:30 (1080p30, soft subs, 477 cues). All 80 beats verified audible (tools/check_audio.py). Silences >3.2 s: title, comp2 pause (3.2 s), end card only.

## Iteration 3 (user: grade each section vs guidelines and iterate)
- Wrote video/grades.md (rubric M C S K H P A, 0-2 each, /14; round-1 grades + planned fixes).
- Script: st2-4 now reference example c-vectors; move1 example; miss1b numbers; new pause beats cut2q, pf5q, halt4q.
- Iteration 3 scene changes reviewed at 480p; final renders launched for Title, Chap2-6, CVectors, SpeyerThomas, Moves, Soundness, Miss, Strip, Toolkit, ProofM, Stuck, Walk, Halt. Chap1 card removed from ORDER.
- Iteration 4 (round 3 of grading, user said "sure"): concrete examples: tool1/tool3 cone of P3->P2 = (0,1,1) lands in regular quadrant (p=-0.036<0<q=3.92); miss1b charpoly c = Phi = x^3-17x^2-17x+1; snd2 (12,6,1) ->s1 (2,6,1) ->s2 (2,0,1) ->s1 e3; Stuck: Dyer contradiction drawn.
- Round 3 done: video 27:47, 83 beats audible; grades.md round 3 appended; averages corrected (9.0 -> 10.7 -> 10.9).

## Iteration 5 (user: "anything we just say is an axiom that we could explain?")
- Added short proofs/mechanisms: sign-coherence via ST (c-vector = ±dim vector), reflections keep lattice/pairing, why c = product (one coordinate at a time, Uy=-U^T x), c^T U c = U, finite-type case (alg1b, FST), p,q>0 on strip via P_i and tau scaling, regular signs mechanism (weak via eigen-growth, strict dlPT), slice reachability by sink/source moves, finitely many roots below a height (nonneg integer combos), n walls per period (one per row), trace inequality proof, Liouville reason (norm is nonzero integer), stat2 "taken on trust" list.
- Iteration 5 done: 85 beats audible; reassembled (see duration in git log message).

## Iteration 6 (user: include recent poly-time work, assuming one conjecture, and why still correct)
- Found in repo (other sessions): writeup now has Theorem P / Cor Lambda (proper orders), Section 8 SELECT (poly selection of class O+), Prop lowerbound, Thm depth, Section 8.6 Conjecture UG, ACCEL (docs/moonshots/accel/REPORT.md). Reading these first.
- Read writeup 1060-1258: depth potential (Thm depth, Cor 6n4), Prop lowerbound (triangle (k+2,2,k): descent >= k/2 steps; mutation distance k/2), Theorem P (seed order closure = totally proper COQ; Lambda(B) = orders with chordless-cycle winding numbers 1/0), Cor Lambda (one order per class suffices; Lambda empty => NO), Lemma reject, Prop anyclass, Cor R2, Lemma gset, Example rotations (n rotations insufficient).
- Read Sec 8: classes = acyclic orientations O in one flip class F (flip potential k); Perron vectors z^{O,±}=X_O^{-T}λ± (kernel of X_O+ρ^{±1}X_O^T); Lemma zflip (z_x -> -ρ^{±1} z_x at flipped source); Lemma perronrule (at most one one-signed class; obtained by reversing arrows between opposite signs); Lemma D (dual basis of c-vectors = −[lifts of cluster-tilting summands], Fu–Keller+NZ); Thm select (exactly one class passes λ+ test; passes iff z one-signed; Perron rule; no Thm M); Cor perronNO (new NO rules w/o Thm M); Prop windingorder (λ0 ∈ Λ(B) in poly time: GF(2) chordless basis, rational solve, Bellman–Ford); Alg SELECT; Lemma R1 (obtuse ends = slice chambers, uses Thm M); Thm selectdecide; Prop selectpoly (poly in n, log β before descent); Sec 8.6 Conjecture UG (height-bounded numbers game with affine macro-firings, q(r)(X+1) steps); Remark ugstatus: UG true r<=2 -> rank 3 poly (ACCEL ≤ 6X²+20X+5 macro-steps, X=O(n^4 log(n(1+β)))); general n: nX+(n−1)(nX+1)max U_r(X); bit sizes O(n^5 log(n(1+β))); ACCEL macro-steps are compositions of moves -> soundness unaffected, end still Π_φ. NOT audited yet. Evidence: 6000 random games ≤6.33(log+1); 25k descents ACCEL ≤124 macro-steps vs ≤12277 moves.
- Read accel REPORT: ACCEL thick/thin, macro-steps = compositions of admissible moves (Lemma F/R moves) => #macro <= #moves <= sum dp - n (depth cap proven) => correctness w/o UG; Thm R3 rank 3 <= 6X^2+20X+5; Thm G ACCEL-R general n reduction to UG_r; bit sizes O(n^5 L) proven; consequence item 7.
- KEY framing: correctness rests on Thm M (+Lemma D, Thm P, published); UG only for the polynomial running time (use proven depth caps; UG says runs end in poly many macro-steps). Rank 3 poly unconditionally (mod Thm M).
- Video updates needed: new chapter "Making it fast" (Thm P/Lambda, Perron rule SELECT, lower bound, ACCEL, UG, why still correct, practice), roadmap 5 parts, walk2 (tau-shift lemma now PROVED), status table (tau-shift proved, strict dominance sourced, Thm P, Thm select, UG), trust list (+Fu–Keller, Neville), recap line.
- Script: new Chapter 6 "Making it fast" (fast1..fast12) inserted before Status (now ch 7); road1 + "final part"; walk2 (lemma now proved via Fu–Keller); stat1 rewritten (dominance sourced, tau-shift proved, Thm P, Select, UG); stat2 + Fu–Keller, Neville/FN; recap1 + poly time line.
- Data: data/select5.json (B = triangle (1,2,2) + tail 3->2, 4->3; 12 classes; O0 = [(0,1),(0,2),(1,2),(2,3),(3,4)] signs + - - + -; 4 flips -> O+ = [(1,0),(1,2),(2,0),(3,2),(4,3)] all +; exactly 1 passes; Perron rule -> O+ from all 12).
- Iteration 6 DONE: new chapter 6 (FastIntro, ProperOrders, Selection, SlowDescent, NumbersGame, FastCorrect in scenes/ch_fast.py), Chap6/Chap7 cards, roadmap 5 cards, walk2/status/trust/recap updated. 97 beats audible. Reassembled.

## 2026-11-14 — feedback round: Coxeter axis + pseudocode "s"
User feedback: (1) Coxeter axis is not defined clearly; (2) in the pseudocode, `s` and the three numbers with bars are never defined.
Plan: find where the axis and the pseudocode appear (script.md, ch3.py Algorithm, disk.py, ch4.py), rewrite narration + visuals, re-render the affected scenes, reassemble.
Checks (scratchpad/axis_check.py, nix python+numpy):
- ρ = 9+4√5 ≈ 17.944.
- The eigenvectors for ρ and 1/ρ have self-pairing 0 (on the circle); the third eigenvalue is −1.
- Target self-pairing is constant in s; log s is arc length along the axis.
- s→0 goes to the ρ end (pt(+1)), s→∞ to the 1/ρ end.
- φ_s(cv) = φ_{ρs}(v).
- Heights = K·sinh(dist to wall), K ≈ 0.0882: start distances 3.44/0.93/3.28, end 0.13/0.75/0.84.
- S in the writeup is n+1 fixed values of s (code uses 1.37, 0.613, 2.91).
Edits:
- axis section becomes 5 beats (axis1, axis1b, axis1c, axis2, axis2b): eigenvectors → on the circle (why) → line fixed by c → glide → "axis" → s as coordinate → heights = pairing, formula, sinh-distance meaning.
- Descent: bar header names φ_s(γᵢ); dashed perpendiculars from target to each wall; s label.
- Algorithm: pseudocode with every symbol defined plus a legend.
- edits done to disk.py (axis beats), ch3.py (Descent, Algorithm), common.py (cue/at). Next: ql test renders.
- ql frames checked; fixed: pseudocode indentation (Text strips leading spaces), box around notes, label backgrounds, y₊ label overlap. Starting final renders of DiskScene, Descent, Algorithm.
- final renders done; assembling
- assembled 39:46 (2386 s), subs muxed, 100 beats audible. Committing.

## 2026-11-14 — question: a rep-theory-free termination proof?
Reading the writeup: the algorithm only uses the arrow version of Theorem M (closure under AR successors). Since u(τ⁻¹X) = ρ⁻²u(X), that reduces to finitely many inequalities on the Perron vectors: for each arrow i→j of Q0, ρ⁻² < r_i/r_j < 1 with r = y⁻/y⁺. Testing this numerically (scratchpad/arrowM.py).
Findings:
- No violation of the arrow inequality in 16,412 random wild connected acyclic quivers (n = 3–7); the extremes come within 1e-8 of both bounds.
- Triangle (2,2,2): h = log_ρ(y⁻/y⁺) has increments 2/3, 2/3, 4/3. Trees: increments exactly 1 (bipartite gives r = 1/ρ on sources/sinks; sink/source flips multiply r by ρ²).
- Averaging identity (checked): r_k = Σ_out α(r_j/ρ) + Σ_in β(ρ r_i), with α + β = 1.
- Arrow version plus directedness gives full Theorem M, so Theorem M ⇔ the finite inequality.
- The other rep-theory input is Speyer–Thomas (key fact, seed orders, soundness); Fu–Keller only for SELECT.

## 2026-11-14 — writing a combinatorial proof (Speyer–Thomas allowed)
Work directory: docs/combinatorial-M/.
Reformulation: a = y⁺ is the right PF vector of M(t) = tN + Nᵀ at t = ρ, with λ(ρ) = ρ+1; c = y⁻ is the right PF vector of M(1/ρ).
Claim G (generalization): for t1 < t2, z = x(t2)/x(t1), every arrow k→j has 1 < z_k/z_j < t2/t1. The special case t1 = 1/ρ, t2 = ρ is the arrow inequality. Infinitesimal form: d log(x_j/x_k)/d log t ∈ (−1, 0). Testing numerically.
Progress:
- Claim G is false; the inequality fails at t ≠ ρ, so the Coxeter eigen-equation is essential.
- Proved: arrows with b ≥ 2, using the local bounds ρ²b²/(ρ+1)² ≤ r_j/r_i ≤ (ρ+1)²/b². Trees and graded quivers: increment exactly 1.
- Reduction: Theorem M ⇔ for every orientation in the reflection class, r strictly increases along each arrow (lower bound only).
- Tight case: a weak b = 1 arrow parallel to a heavy path (square path: increments 2/3 ×3 and 2 − ε).
- WebSearch hit the session limit.
Next: test whether the inequality holds for real weights ≥ 1 (then an analytic proof is plausible) or needs integrality (then it must be root-theoretic).
- Real weights ≥ 1: no violations; weights < 1: violations. So the proof needs only b ≥ 1, not integrality.
- Stopped at the usage limit; status written to docs/combinatorial-M/NOTES.md.

## 2026-11-14 (resumed) — proof of the arrow inequality found
Balanced flows: each arrow e = k→l carries forward flow F_e = ρ b c_k a_l and backward flow G_e = b a_k c_l. Flow is conserved at every vertex (in = out = (ρ+1)a_k c_k), and G_e/F_e = ρ^{δ_e} with δ_e = increment − 1.
Take the arrow e0 = i→j with D = max|δ| ≥ 1. At i and at j, the other edges must carry the net flow G0 − F0 back while their in/out ratios stay within e^{±2LD}. This forces each of their inflows to be ≥ b0 w_i w_j e^{−LD}. Hence cosh L ≥ b0 cosh(LD), so D ≤ 1. Equality propagates to all edges, giving a cycle of single arrows (affine), a contradiction. This is exactly where b ≥ 1 is used.
CORRECTION: "fundamental chamber meets the axis for every orientation" is FALSE (a linear path has spread 3). Only the arrow version matters.
New: axis chamber = slice chamber, proved directly. The affine function u ↦ φ_u(e^Σ_k) is positive on (u(x_k), u(τx_k)) by the arrow inequality. This needs no root classification and no strictness lemma.
- Numerical checks: test_slice.py (flow inequality: 0 failures on D > 0 cases; slice-chamber theorem: 0 failures in 9216). test_recip.py: one non-palindromic minimal polynomial of ρ in 1089 quivers, so the Galois route is insufficient. A better argument works instead: Corollary 2.3 (p, q ≠ 0 on all real roots, via Φ^{∓m}β heights → 0).
- Wrote docs/combinatorial-M/PROOF.md: Theorem 1 (arrow inequality, b ≥ 1), Corollary 1.1 (χ(c,a) > 0), Lemma 3.2 (BGP on roots), Theorem 2 (axis chambers = slice chambers), Corollaries 2.1–2.4. Table: every rep-theory input of Theorems A, B′, D replaced; remaining inputs are ST/NZ, (H5), Tits, Dyer, BDSW.

## 2026-11-14 — request: add the elementary proof to the video
Plan: read chapter 4 (strip, Theorem M, toolkit, proof, stuck, walk) and decide where the flow proof goes.
Decision: the elementary proof becomes the main proof of Theorem M (arrow form) in chapter 4. Toolkit + ProofM move to an appendix after the Recap, with an appendix card.
New scenes (scenes/ch4flow.py): FlowSteps, FlowConserve, FlowExtremal, SliceChamber.
Rewrite: strip1, cut1, cut1b, cut2, cut2b (no regular roots, no tilting), thm1 (arrow form ⇔ r_i < r_j < ρ²r_i), stat1, stat2 (trust list).
- scenes written (ch4flow.py, Appendix card, Status, assemble order); ql renders next
- resumed: fixed FlowSteps center vector; finishing the condensed version (renders, assembly)
- ql layouts fixed; final renders: Strip TheoremM FlowSteps FlowConserve FlowExtremal SliceChamber Status Appendix
- final renders done; assembling
- assembled 45:38 (2737.7 s), subtitles muxed, 116 beats audible; committing
