# MIRA2 journal

## Goal
Computable family of quiver pairs (Q_n, Q'_n) from "halt at the (n+1)-th beep" wrappers around Mira-Cult Stair26,
compiled by our TM->quiver pipeline; (1) every pair MutEquiv (Lean, unconditional); (2) the Pi_2 arithmetization of
"forall n, Q_n ~ Q'_n" is not provable in PA (Lean, our own PA syntax/provability). User rule: use Mira-Cult skeleton,
rewrite everything ourselves, cite. Phase 1: blueprint docs/formalization-survey/mira2/BLUEPRINT.md + message main
with plan/size before Phase 2.

## Current state
2026-12-08: MILESTONES (1), (2), (3) ALL DONE. 4,266 lines, 16 files in lean/QuiverMutation/PAIndep/ (+ Lift,
Repr, Family, Growth, Main). Headline `PAIndep.hardy_independence` (Main.lean) + hardy_family_mutEquiv,
hardy_family_computable, hardy_family_skew, hardy_pa_not_proves, hardy_pa_independent; generic versions in
Family.lean over `GrowthSource`. All axioms standard. Docs: mira2/BLUEPRINT.md STATUS section.
Remaining (separate milestone, needs coordinator go): Stair26 GrowthSource (rewrite of their dynamics + worm
engine). Optional: Σ₁-completeness.

## Plan
1. Survey Mira-Cult repo structure (pa-independent-beepers, tmlib, pa-logic, l2-logic, buchholz-ordinals).
2. Survey our pipeline (Exec/PerProgramSC2, PerProgramC, StdMachines, CollatzCycle).
3. Write blueprint; message main.

## Log
- 2026-12-07 survey. Mira-Cult Stair26 package uses only tmlib (3.2k) + own 34.7k lines; pa-logic/l2/buchholz are
  for the hydra beeper (NOT needed). Their PA: Spec.lean (Hilbert calculus, Form with eq/lt/imp/neg/all, ind schema),
  CutElim/{InfForm,InfProof,PAEmbed,Bounding} (~2.2k) + Ordinal(623)+OrdinalProps(1444)+PAOrdinalAnalysis(677):
  PA |- forall x exists y Sigma1 => witnesses <= F_alpha(x). Stair26 dynamics+worm/Hardy growth ~20k lines
  (Machine26Stair/*, Worm/*, Stair26/*).
- KEY FINDING (crux): PA-unprovability of "forall n, Q_n ~ Q'_n" via witness bounding needs a LOWER BOUND on mutation
  certificate size (quantitative soundness of the compiler); per-component PA equivalences do not transfer to the
  uniform sentence. Our AC+Tang soundness proofs (Mathlib HNN, Britton) are qualitative -> quantitative version is
  research-level. WAY OUT: recursion theorem. Tang/Main.lean has tangQuiver c n (universal, Computable2,
  tangQuiver_spec: (c.eval n).Dom <-> MutEquiv tangB0 (tangQuiver c n)); KDesc/BusyBeaver.lean has
  computablePred_within. Self-referential program c (Mathlib fixed_point2): on n, for t=0,1,..: if
  MutEquivWithin t tangB0 (tangQuiver c n) then loop; elif Stair26 has n+1 beeps by t then halt. Then c halts on
  every n (guard never fires, else soundness contradiction) and every certificate has length > T_n.
- PA formula: generic Sigma1-representability of Nat.Primrec graphs (+ Mathlib evaln primrec) gives Def/Chk;
  robust theorem "for EVERY Sigma1 definition of the family map and checker".
- Option F: replace Stair26 by Wainer F_eps0 (saves ~20k lines; quiver size unchanged since tangN is fixed).
- Design decided (see BLUEPRINT.md): generic theorem over a "growth source" (computable stage predicate whose
  first-success time T(n) eventually exceeds every F_alpha); instance F = Hardy iteration H_{tau_{n+1}}(n) on our own
  CNF ordinals (cheap); instance S = Stair26 (needs rewrite of their ~18k lines of dynamics+worm engine).
  PA side: own Hilbert PA (named vars, like Mira-Cult Spec), own E0 + F, normed infinitary calculus + cut elim +
  Sigma1 bounding (Mira-Cult CutElim skeleton), semantic-only representability of Nat.Primrec (Mathlib Nat.beta).
  Main theorem quantifies over EVERY Sigma1 formula defining the certificate predicate + existence of one.
- 2026-12-08 session restarted; BLUEPRINT.md written; messaging main.
- 2026-12-08 coordinator APPROVED: Hardy first (source F), Stair26 later as separate milestone; generic interface must accept S unchanged; docs must say family = guarded wrapper, Computable not #eval-able; send status after (1) PA half, (2) generic theorem, (3) Hardy instance.
- 2026-12-08 Syntax.lean (Tm/Fm, sat, subst, Substitutable, Derives) + Sound.lean (sat_subst, sat_congr,
  Derives.sound, consistent) BUILD OK. Note: Tm.subst arg order is (t x s) so t.subst x s works.
- Ordinal design (file 3): own type `inductive CNF | zero | term (e : CNF) (n : ℕ) (a : CNF)` = ω^e·(n+1)+a;
  NF: tail lead exponent < e; lex order; MAX-norm N(term e n a) = max (n+1) (max (N e) (N a)) (as Mira-Cult:
  keeps N(ω^μ·2) ≤ k for k≥2 so cut-elim stays inside norm k); fund seq standard: ω^{e+1}[k] = ω^e·(k+1),
  ω^λ[k]=ω^{λ[k]}, ω^e·(n+2)[k] = ω^e·(n+1)+ω^e[k]; F_0 x = x+1, F_{α+1} x = F_α^{x+1} x, F_λ x = F_{λ[x]} x.
  WF via strict-mono repr into Mathlib Ordinal. Key lemma: strict Bachmann (β<λ, Nβ≤k ⇒ β<λ[k]) ⇒
  F_step_iter (β<α, Nβ≤k ⇒ F_β^{k+1}(k) ≤ F_α(k)).
- 2026-12-08 E0.lean BUILD OK: CNF (term e n a = ω^e(n+1)+a), lt/le/trichotomy, NF (ctors NF.nil/NF.cons!),
  E0 := abbrev subtype, E0.wf (direct Acc proof), norm (max), isSucc (Bool), fund, fund_spec/NF.fund/fund_lt,
  le_fund_of_isSucc, lt_fund_of_limit (strict Bachmann). Next: FGH.lean (F on E0 via WF rec, Reach, mono, step_iter).
- 2026-12-08 FGH.lean BUILD OK: fund_isSucc_indep, Reach (+prefix, opow, trans), reach_zero, wfun, reach_coeff,
  fund_reach; E0.fund, E0.F (WF rec), F_zero_eq/F_succ_eq/F_limit_eq, lt_F, F_fund_le, F_le_of_reach, F_lt_succ,
  F_strictMono, F_mono, F_step_iter, F_le_of_lt.
- DESIGN for the infinitary part (deviates from Mira-Cult, simpler): Sigma1 class = atoms, negated atoms, and/or,
  ex, and bAll x (var y) p (x≠y) ONLY (variable bounds). Then the invariant "all var values ≤ k" holds in
  bounding, Sig k needs V ≤ k, and the bound is F α k (no liftOrd / shiftExp1 / iterStepParam in bounding).
  stepParam k = k*k+2k (bump rule) only for the embedding (term values). Cut formulas and/or: inversion + 2
  lower cuts, heights ω^μ·2, ω^μ·3 (needs k ≥ 3). all/ex: reduction lemma, height ω^μ+β (β<ω^μ) / ω^μ·2.
  Induction axiom: all-rule premises n at heights ω·(n+1)(+1,+2) (norm n+1 ≤ max k n+1), conclusion ω^2+c.
  Files: Ord.lean (succ, addNat, ofNat, opow, omegaMul, max, F_bump_step), InfForm, InfDer, CutElim, Embed, Bound.
- 2026-12-08 Ord.lean BUILD OK (LinearOrder E0, N, ofNat, succ (+le_of_lt_succ, succ_le_of_lt), addNat,
  opow, oterm μ n β hβ (=ω^μ(n+1)+β), omul, iterOpow, F_succ, F_one, stepParam, F_bump_step).
  InfForm.lean BUILD OK (IF, neg, T, rk/RankLe (formula-first recursion!), tr, Fm.depth, rankLe_tr, T_tr,
  tr_congr, tr_update_of_not_mem, tr_subst). Next: InfDer.lean.
- 2026-12-08 InfDer.lean BUILD OK: Der r α k Γ (ax/and/or/all/ex/cut/bump), mono/weakenCtx/weakenOrd/weakenParam,
  sub_cons/sub_cons2/mem1/mem2/mem_of_ne, macro `subs` (perm subsets), elim_false, inv_or, inv_and, inv_all,
  identity (height ofNat (2r), k ≥ 2r). NOTE: inside namespace Der write IF.or/IF.and/IF.all (else Der ctor).
  Next: CutElim.lean (Hred μ β, reduce, lower (k ≥ 3), cut_elim via iterOpow).
- 2026-12-08 CutElim.lean BUILD OK: Hred, Der.reduce, Der.cut_top, Der.lower (k≥3), Der.cutElim (iterOpow).
  Next: Bound.lean (EvalB, Sig, bounding, Sigma1 on Fm with ball x (var y), sig_tr, then pi2 theorem after Embed),
  then Embed.lean (plan: QF axioms via generic true-QF lemma + soundness; allInst via bump_iter + iterSP term
  bound; ind via heights gH n j = ω·n + j (norm max n j) and ω^2 + j at the top).
- 2026-12-08 Bound.lean BUILD OK: EvalB (+mono, T), Sig (+mono, inv_*), Der.bounding (cut-free ⇒ ∃X, EvalB (F α k) X),
  Sigma1 (eq/lt/neq/nlt/and/or/ex/ball x y, x≠y), sig_tr. NOTE again: in namespace IF.Sig write IF.lit/IF.ex etc.
  Next: Embed.lean: Emb p := ∃ α r k₀, 3 ≤ k₀ ∧ N α ≤ k₀ ∧ ∀ k ≥ k₀, ∀ ρ ≤ k, Der r α k [tr p ρ].
- 2026-12-08 Embed.lean (partial) BUILD OK: Der.up/or'/and'/ex'/id', IF.QF/qd/der_true_qf, Fm.QF, qf_tr, Emb,
  emb_of_fin, emb_qf, emb_mp, emb_gen, emb_ax1/2/3, emb_allDist, emb_allVac, iterSP, tdepth, val_le_iterSP,
  Der.bumpIter, emb_allInst, emb_eqLeib. LESSONS: give membership as positions (List.mem_cons_self, Der.mem1/mem2),
  pin implicit k/j before `by omega`, heights must match syntactically. Next: gH, tr_ind, ind_chain, emb_ind,
  embed, pi2_bound.
- 2026-12-08 Embed.lean DONE (gH, w2, tr_ind, ind_chain, emb_ind, embed, pi2_bound). Milestone (1) reported.
- 2026-12-08 Milestone (2) design: certificate = length bound L (Chk(n,L) :⟺ MutEquivWithin L tangB0 (Q'_n)).
  ROBUST headline: ∀ Φ Sigma1, (∀ρ, Φ.sat ρ → MutEquivWithin (ρ 1) (Q (ρ 0)) (Q' (ρ 0))) → ¬ PA ⊢ ∀0∃1 Φ
  (no free-var condition needed). Plus exists Chk Sigma1 defining MutEquivWithin exactly (Repr via Nat.Primrec
  induction: rename/perm2 placement, PairF, BetaF (internal vars 100..102), prec via Nat.beta/unbeta; Computable
  via Code.exists_code + evaln_complete + primrec_evaln), sentence true, ¬PA ⊢ ¬∀∃Chk.
  Guard lemma (correct direction!): MutEquivWithin L tangB0 (Q'_n) → ∃ t < L, stage n t (else guard fires at
  least t₀ ≤ L ⇒ c★ diverges, contradicting tangQuiver_spec). GrowthSource: stage Computable₂, total,
  dominates: ∀ α K, ∃ n ≥ K, ∀ t ≤ F α n, stage n t = false.
- 2026-12-08 Coordinator: widen to STANDARD Σ₁ (∀x<t, ∃x<t arbitrary terms). Plan (lift-style, ~300 lines):
  Lift.lean: iterSP/tdepth/val_le_iterSP moved from Embed; onePlus, shift (ω·α), lift d α := addNat (shift α) (d+1);
  lemmas addNat_shift_lt (β<α ⇒ shift β + m < shift α), stepParam_le_iter, F_succ_ge, F_addNat_iter
  (F γ (iterSP m k) ≤ F (γ+m) k), F_lift_step (d+2≤k, β<α, Nβ ≤ iterSP d k, x ≤ iterSP (d+1) k ⇒
  F (lift β) x ≤ F (lift α) k). Bound: Sig d k (ball: V ≤ iterSP d k, ∀ n<V, Sig d (max k n) (f n)); bounding
  bound F (lift d α) k; Sigma1.ball x t (x ∉ t.vars); Fm.tdm (max term depth); sig_tr needs tdm p ≤ d.
- 2026-12-08 WIDENING DONE: Lift.lean (iterSP, tdepth, val_le_iterSP moved here; onePlus, shift, addN, lift,
  F_addNat_iter, F_lift_step); Bound.lean now standard Sigma1 (ball x t, x ∉ t.vars; Sigma1.bex), Sig d k,
  bounding gives F (lift d α) k; Fm.tdm; pi2_bound unchanged statement for standard Σ₁. Axioms OK.
  Next: Repr.lean (rename, perm2, Rep.place, PairF, BetaF, Rep for Nat.Primrec, computable predicates).
- 2026-12-08 Repr.lean DONE (rename, perm2, Rep(.place), PairF, BetaF (Small, vars<100), rep_zero..rep_prec, rep_of_primrec, exClose/close_sigma1, sigma1_of_computablePred). Next: Family.lean (GrowthSource, certTest, guardFn, cStar via fixed_point₂, guard lemma, family_mutEquiv, pa_not_proves, exists_chk, pa_independent).
- 2026-12-08 Family.lean DONE. NOTE: certPred_computable_raw needs maxHeartbeats 1000000 (slow theorem elaboration with tangB0); famQ/famQ' are abbrevs; used of_eq + rfl to pass to famQ form.
- 2026-12-08 Milestone (3) plan (Growth.lean): E0.H (Hardy, WF rec), hstep on E0×ℕ, tau k (τ_0=0, τ_{k+1}=ω^{τ_k}).
  Laws: H_prefix H(ω^e(n+1)+a) x = H(ω^e(n+1)) (H a x); H_coeff; H(ω^e(n+1)) = (H ω^e)^[n+1]; H (opow β) = F β.
  Iteration: (hstep^[t] (α,x)).1 = 0 → H α x ≤ x + t; totality by WF. stage n t := (iter from (τ_{n+1}, n)).1 = 0.
  Domination: α < τ_m; for n ≥ max(K, m+2, Nα+3): β := succ(succ α) < τ_n, F(τ_n) n ≥ F β n ≥ 2F(succ α)n+1 > Fα n+n.
  Computability: codes enc zero = 0, enc (term e n a) = pair (enc e) (pair n (enc a)) + 1; isSuccC, fundC by
  Primrec.nat_strong_rec; hstepC; tauC; stage Primrec via nat_iterate; enc commutes.
- 2026-12-08 Growth.lean part 1 DONE: E0.H, H_prefix, H_coeff, H_mul, H_opow (H ω^β = F β), hstep, H_le_of_iter, iter_reaches, tau, exists_lt_tau, tau_mono, tau_limit, succ_lt_of_limit, iter_dominates. Next: codes enc/isSuccC/fundC, Primrec (nat_strong_rec), stageC, hardySource.
- 2026-12-08 Growth.lean DONE (codes, isSuccC/fundC via nat_strong_rec, hstepC, tauC, stageC, hardySource) + Main.lean (hardy_* headlines). Milestone (3) reported. CheckAxioms all standard.
