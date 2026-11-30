# Journal: Track Q blueprint (Tang reduction)

## 2026-11-29 start
- Task: write BLUEPRINT-Q.md. Next: read INTERFACE.md, ASSESSMENT.md, paper §§1-8, Lean Basic/NZ/ReflClass.
- Read INTERFACE, ASSESSMENT, paper lines 1-300 (§2). Next: paper 300-800.
- Read paper §§3-8 (lines 300-800). Next: Lean Basic, ReflClass, NZ, Glue, ConnMut.
- Read Lean Basic/ReflClass/NZ/ConnMut/Glue. Convention matches (1.1). Library has no axioms; ReflClass imports TheoremA (heavy but axiom-free). Design ideas so far: replace PushoutI/G0 and free-product normal forms by permutation reps (Perm G with coset-reversal involutions T(h)=r(h)h^-1r(h); Perm(Bool x G) for commutator). Next: grep Mathlib ping-pong APIs.
- Ping-pong APIs found: Monoid.CoprodI.lift_injective_of_ping_pong (hcard, X, hXnonempty, hXdisj, hpp), FreeGroup.injective_lift_of_ping_pong (X Y sets, hX: a i • (Y i)ᶜ ⊆ X i). Plan §3: W := CoprodI C2xC2, faithful on rowspace via ping-pong with Tang's cone sets; iota-fixed => closure c_i needs Word map lemma. Next: grep CoprodI for map/Word API.
- Major design decisions so far (2026-11-29):
  * §2: no PushoutI, no free-product normal forms. G0 never named: relator list R = subst(rels) only (q^2 relators not needed).
    (=>) via chi: F -> Perm(Bool x G), x |-> swap, t_i |-> T_i (coset-reversal T(h)=r(h)h^-1 r(h), r = rightRel rep), s_i |-> T_i*L_{a_i}, pads |-> 1.
    (<=) via centrality of pi(R_j) in F/N. M handled by Omega = {Lam(a,b)} u {Lam(a,b)S}, (a,b) in M; case Lam(a,b)S impossible by adj anti-automorphism; b central => b=I by Gamma(4).
    Swap-invariance of M replaces theta-invariance of N.
  * Ping-pong for F into SL2: FreeGroup.injective_lift_of_ping_pong on nonzero Z^2 vectors, g_j = U^j V U^-j acts as V in (p-4jq, q) coords; X_j: p'q>=0,|p'|<|q|; Y_j: p'q<0,|p'|<|q|.
  * §3: no abstract W. Lists of generators; syllable normal form via stack; ping-pong invariant from x0=-1^T D (positive, symmetric);
    adjointness (rowAct ks (y^T D)).y' = (rowAct ks.reverse (y'^T D)).y; frame => x0.ks symmetric => all syllables c_i => product of r's. Needs f injective (fixed 4 vectors: I and U^jVU^-j, j=1,2,3 assigned to x,pad0,pad1).
  * §5 invariant Shape(B; sigma, d): principal = B0∘sigma, markers = Mk_s∘sigma (no sign changes when sigma updated by swap), data = 4 d∘fst∘sigma.
  * §6 gadgets for all ordered pairs (f,g), attached iff f≠g. Components via block-diagonality + connectivity.
  * §7 p_f need not be prime: p_f = Pbase + idx f, Pbase = K* + |Fr| + 1.
- Next: grep Mathlib Computability for Int primrec, ofFn, REPred lemmas, halting_problem, ManyOneReducible.
- Computability facts: Primcodable ℤ exists only via Denumerable.int (encode = intEquivNat); NO Primrec lemmas for ℤ arithmetic in Mathlib -> need IntPrimrec file (~300 lines).
  Available: Primrec.dom_finite, Primrec.fin_curry/fin_curry₁, Primrec.list_foldl, Primcodable.finArrow, Partrec.dom_re, Partrec.rfind,
  Computable.find, ComputablePred.computable_of_manyOneReducible, halting_problem(_re).
- Quiver pipeline decided: M6(Y) on ι6=(Kp⊕Gad)⊕Fr -> scale -> attach triangles (ι7=ι6⊕Fr×Bool×Fin3) -> reindex to Fin N.
  Chain: RowOrbit ⟺ Reach5(Shape) ⟺ MutEquivFix(M6) ⟺ MutEquivFix(scaled) ⟺ GMutEquiv(M7) ⟺ MutEquiv(Fin N).
- Next: write probe file scratch-Q/Probe.lean checking API names.
- Probe 1 OK: all API names verified (see Probe.lean). No MulAction SL2 on Fin 2 → ℤ (define custom action on nonzero vectors).
  injective_lift_of_ping_pong needs ι and G in same universe (fine: Type). Primcodable (Mat N) := Primcodable.finArrow works.
- Next: python sanity checks (gadget general b, pair move, ping-pong, lin. independence) in scratch-Q/checks.py.
- Python sanity (scratch-Q/checks*.py): gadget +8 for all b in [-50,50]; det of 4 fixed vectors 16384; pair-move Shape lemma 200 random trials OK;
  §3: c_i on f(z)=f(r_i z), ping-pong invariant (2000 words), adjointness, c_i preserves symmetric rows; Λ/S/r_g identities; ping-pong regions. All OK.
- Next: probe 2 (decide on 6x6 gadget with generic gmutate, more API names).
- Probe2 OK: decide proves 6x6 gadget word (b=0); mutate = gmutate by rfl; TGen deriving DecidableEq,Fintype ok; DecidableEq (Mat N) ok.
- FreeGroup names confirmed: FreeGroup.lift_apply_of, FreeGroup.lift_mk, FreeGroup.range_lift_le, FreeGroup.range_lift_eq_closure, FreeGroup.map.of.
  Also confirmed: Subgroup.closure_induction_left, MonoidHom.eqLocus, SpecialLinearGroup.coe_inv (= adjugate), Quotient.mk_out, Int.dvd_antisymm,
  Finite.injective_iff_bijective, Fintype.card_le_of_injective, commutatorElement_def, Equiv.Perm.mul_apply.
- API verification done. Next: write BLUEPRINT-Q.md in sections (header/design, chain, milestones Q0..Q9, barriers, computability, estimates).
- Resumed after interruption (coordinator: Track N blueprint done; WordProblem/Defs.lean provides Word, IsTrivial). Next: skim BLUEPRINT-N.md for file/namespace names, then write BLUEPRINT-Q.md §0 header.
- Track N: Defs.lean (namespace WordProblem) gives Word, IsTrivial; Track Q imports QuiverMutation.WordProblem.Defs.
- Milestone plan fixed: Q0 GMat+RowOrbit defs, Q1 Normalize (Lemma 4.1), Q2 MainComp+PairMove, Q3 Core (Prop 5.1 fwd), Q4 Gadget (§6),
  Q5 Unfreeze (Prop 7.1 generic), Q6 QuiverReduction (scaling, gcd, M7, intermediate thm), Q7 Frame (§3), Q8 Reflection+PingPong (§2),
  Q9 IntPrimrec+REPred, Q10 Instance, Q11 Main. Writing BLUEPRINT-Q.md section 0-1 now.
- Wrote BLUEPRINT-Q.md §0 (interface remarks, convention check, design decisions, design rule) and §1 (chain). Next: §2.1 basics + §2.2 Lemma 4.1.
- Appended §2.1 (T1-T10) and §2.2 (Lemma 4.1 full proof incl. bubble, strict, pull_last). Next: §2.3 Prop 5.1 (Shape invariant).
- Appended §2.3 (Shape, pair move, decomp induction, converse). Next: §2.4 gadget/§6.
- Appended §2.4 (gadget general b, correction lemma, components). Next: §2.5 unfreezing/§7 (Prop 7.1, gcd, scaling, p_f).
- Appended §2.5 (attach, Prop 7.1 with restricted charge T11, scaling, gcd g1-g3, PHyp, computable p). Next: §2.7 frame (§3), §2.8 group (§2).
- Appended §2.6 (row orbits) and §2.7 (frame_iff, steps a-f). Next: §2.8 group theory (ping-pong, F/theta/T/N/M, permutation reps, Lambda/S/Omega, data words, FrameHyp).
- Appended §2.8 (group side complete). Next: §2.9 instance + computability, then §3 milestones.
- Appended §2.9. Fixing kappa0 wording, then §3 milestones.
- Final milestone list (renumbered): Q0 GMat+RowOrbit(common defs incl. EHyp,V4,bil,refl,FrameHyp,fRow) 1.1k; Q1 Normalize .95k; Q2 MainComp+PairMove 1.1k;
  Q3 Core .85k; Q4 Gadget 1.35k; Q5 Unfreeze 1.25k; Q6 QuiverReduction 1.1k; Q7 Frame 1.55k; Q8 PingPong+Words .9k; Q9 Membership 1.3k;
  Q10 IntPrimrec+REPred .75k; Q11 Instance .7k; Q12 Main .65k. Total ~13.6k. Critical path Q0→Q2→Q4→Q6→Q11→Q12 ~6k.
- Writing §3 milestones Q0-Q6 now.
- Appended Q0-Q6. Fixing λ identifiers in Q6 block and v0/IsKp in Q3.
- Fixes applied. Next: Q7-Q12 milestone entries.
- Appended Q7-Q12. Next: §4 totals/critical path, §5 paper issues, §6 verified API, §7 pitfalls.
- BLUEPRINT-Q.md complete (all sections written). Next: final consistency check (grep for TODO, check numbering), then report.
- 2026-11-29 DONE: BLUEPRINT-Q.md (1199 lines) complete and checked (headings, Q numbers in §1 fixed). Report sent to coordinator.
