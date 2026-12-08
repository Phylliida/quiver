# SURF journal

## Goal
Quivers from triangulated surfaces (FST Acta Math 2008, math/0608367; FeST JEMS 2012, 0811.1703) in Lean,
standard axioms, unconditional. Parts: (1) combinatorial model of (S,M) + ideal/tagged triangulations;
(2) B(T) (FST Def 4.1), skew-symmetry, flips = mutations (FST Prop 4.8, tagged §9);
(3) flip-connectivity (FST Prop 3.8/7.10), mutation-equivalence, mutation-finiteness |b_ij|<=2, finite class;
(4) blueprint later milestones (FeST classification, FN Prop 16.10).
Lean dir: lean/QuiverMutation/Surfaces/. Docs: docs/formalization-survey/surf/.

## Current state
2026-12-08: Phase 1 DONE (BLUEPRINT.md written, main messaged). Phase 2: M1 (Surfaces/Gluing.lean) next.

## Plan
Phase 1: download papers, read FST defs, blueprint docs/formalization-survey/surf/BLUEPRINT.md, message main.
Phase 2: formalize parts 1-3.

## Log
- 2026-12-08 start.
- Downloaded FST (docs/papers/fst-math0608367/src/main.tex) and FeST (docs/papers/fst-mutfinite-0811.1703/src/quivers41.tex).
  FST numbering verified from LaTeX counters: Def 2.1 surfaces, Def 3.5 flip, Prop 3.8 flips connected (cites Harer/Hatcher/Mosher),
  Def 4.1 B(T) (entries in {0,±1,±2}), Prop 4.8 flip=mutation, Prop 4.10 class indep. of T, Def 7.1 tagged arcs,
  Prop 7.10 tagged flip graph connected (except closed once-punctured: 2 comps), Def 9.2 tau(C,eps)/C°, Lemma 9.3,
  Def 9.6 B(T)=B(T°), Lemma 9.7 tagged flip=mutation, Cor 12.2 mutation class finite, Prop 12.3 class = {B(T) ideal}.
- ENCODING IDEA (key): darts D=Fin N, sigma (order 3, fixed-point-free; triangles = orbits, sigma = clockwise successor),
  alpha (involution; fixed points = boundary segments). FST Remark 2.? ("glue oriented triangles along a partial matching
  of sides") is exactly this. Flip of arc {e1,e2=alpha e1} with e2 not in triangle of e1: keep alpha, change sigma:
  e1->y1->x2->e1, e2->y2->x1->e2 (x=sigma e, y=sigma^2 e). Arcs = alpha-orbits of size 2 are INVARIANT under flips,
  so B(T) and B(f T) live on the same index type {d // d < alpha d}.
- Essential-arc conditions automatic for gluings (Euler count: no triangulated unpunctured monogon/digon).
- Mutation-finiteness does NOT need flip-connectivity: class(B(T)) subset {B(T')∘perm : T' gluing on same darts/alpha};
  folded arc i with loop r: rows/cols i,r of B equal, b_ir=0, so mu_i B = (mu_r B)∘swap(i,r) = B(f_r T)∘swap.
- Prop 4.8 proof plan: B_ij = sum over darts; outside the 6 quadrilateral darts contributions unchanged (pi changes
  only for arcs whose old and new pi-values have all darts inside the quadrilateral). Inside: finite identity over the
  10 gluing patterns of {x1,y1,x2,y2} and local types of i,j -> decide.
- Flip-connectivity (Prop 3.8) is topology (Harer/Hatcher). Combinatorial substitute: same invariants (chi, p,
  boundary cycle lengths) => flip-connected up to isomorphism (= Prop 3.8 modulo mapping class group, which is what
  Prop 4.10 / Prop 12.3 need). Requires a combinatorial classification-of-surfaces-by-flips proof: BIG.
- Phase 1 done: docs/formalization-survey/surf/BLUEPRINT.md; scripts/flip_local_check.py (262 cases, 16 failures = 'pi a folded', excluded by lemma).
- Design: Gluing D with σ α : D → D functions (σ∘σ∘σ=id, σ d≠d, α∘α=id); Arc α := {s : Sym2 D // ∃ d, α d ≠ d ∧ s = s(d, α d)}.
  B a b = Σ_{d, ¬SF d} (χ a d χ b (σd) − χ b d χ a (σd)), χ a d = [arcOf d = some (π a)].
- Coordinator APPROVED plan (2026-12-08). M5 requirements: (1) explicit complete hypotheses: connectedness, orientation
  convention (σ order 3), equal #darts and #punctures, boundary correspondence (components + marked points each); derive
  genus equality from Euler characteristic, so statement = "same surface type ⇒ flip-connected up to iso";
  (2) docs + M5 docstring: precisely FST Prop 3.8 modulo MCG; isotopy-level not formalized; identification of dart
  gluings with topological surfaces (classification) is outside the library; (3) consequences (Prop 4.10, 12.3 ⊇,
  7.10) stated for the combinatorial surface type, unconditionally. Keep HANDOFF section current.

## HANDOFF
- State: M1 DONE (Surfaces/Gluing.lean: Bmat, Bmat_skew, abs_Bmat_le_two). M2 core DONE: Surfaces/Flip.lean
  `Gluing.flipCore_Bmat` = FST Prop 4.8 (axioms: propext, choice, Quot.sound). FlipLocal.lean (finite model, decide +kernel).
  M3 DONE: Surfaces/MutFinite.lean: gmutate_Bmat_eq_flip (folded-arc trick), flipSeq (reset trick keeps α defeq),
  gmutateSeq_Bmat_eq_flipSeq (Prop 12.3 ⊆), mutationClass_finite (Cor 12.2), abs_gmutateSeq_Bmat_le_two. All axioms std.
  Next: M4 (Surfaces/Vertex.lean: vertices, punctures, boundary succ, invariance under flips) then M5.
- Build: cd lean && lake build QuiverMutation.Surfaces.<File>; toolchain PATH in COMMON.md.
- Next steps: M1 Gluing.lean (structure, Arc, arcOf, SF, piD/piA, χ, Bmat, skew, |b|≤2) → M2 Flip.lean/FlipLocal.lean → M3.
- M1 done. FlipLocal.lean: model positions 0..5 = e1,x1,y1,e2,x2,y2; Pat (6 bools); local_identity, side_kinds, outer_kinds
  all by `decide +kernel` (plain decide times out). Build helper: docs/formalization-survey/surf/scripts/build.sh <File>.
- Flip.lean plan: sixPos e : Fin 6 → D; pat G e : Pat; R1 alpha_pos_iff (u≠v); σ_pos/flipσ_pos; SF_pos/SF'_pos;
  sum split into six + outside; prof a = filter (arcOf (sixPos u) = piA a); piD_pos = arcOf(sixPos(piOld b u));
  π changes only when rep a on a matched side; trace lemma = traceOfPos.
- 2026-12-08: flipCore_Bmat proved (Flip.lean ~560 lines). CheckAxioms.lean scratch file in Surfaces/.
- M3 done. Gotcha: rewriting a Gluing equation inside `Bmat` fails (motive: Arc depends on α); use Bmat_mk_congr
  (σ-equality with syntactically equal α) instead. flip defined with α := G.α literally; flipCore := G.flip e (abbrev).
