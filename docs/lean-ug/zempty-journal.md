# WP7 (Z = ∅ caught by Pair + Flip) — journal

## 2026-11-29 session start
- Task: WP7. Step 2 (Theorem C⁺) first, then Step 1 (bounded Gram), then combine.
- Files: lean/QuiverMutation/UserImpl/ZEmpty*.lean, axioms in lean/Tests/Axioms5.lean.
- Plan: read blueprint WP7 + progress section, then paper sources, then Lean inventory.
- Read blueprint WP7, fable/REPORT §3.1–3.3, PROVER-INSIGHTS R6.2, COMPLETENESS §2, §8.2, §18, §20.
- Next: survey Lean inventory (AdjModel, Moves, InfRun, RulesPair, RulesFlip, LemmaP, RulesGen, Model).

## Plan (after reading sources + Lean inventory)
### Step 2 (Theorem C+) — formal plan
- `act M C := fun i => M *ᵥ C i`. Equivariance under IsAut U M (Mᵀ U M = U):
  adjStep U ψ (act M C) = (adjStep U (ψ ᵥ* toReal M) C).map (fun r => (r.1, act M r.2)); same for adjIter.
- Pencil P(σ) = σ•vp + σ⁻¹•vm' (vm' = ±vm as in beaconOf); ψ = P(s); Lemma P gives ψ ᵥ* M = P(sκ).
- Sign tests are of the form 0 < σa + b/σ: eventually constant as σ → σ∞ (σ∞ ≠ 0) from one side.
  Hence adjStep / adjIter at P(σ) from a fixed frame are eventually constant (filter 𝓝[<] or 𝓝[>]).
- Main: Gram G* recurs at t_k; M_k with Γ(t_k) = act M_k Γ(t_0); σ_k = sκ_k bounded away from 0, ∞
  (heights in [0,H], vp, vm' nonzero, frame a basis); distinct (strict height decrease); subsequence
  converging from one side; limit orbit C^(j); θ∞-heights permuted along it (total = lim total height);
  pigeonhole (gram, height vector) → Y ∈ Aut with θ∞∘Y = θ∞ → κ_Y = 1 → equal heights at two times. Contra.
- Genericity is NOT needed in Step 2 (nor, it seems, in Step 1).
### Step 1 — re-derived (no gap found so far)
- Particle chain Φ t = Γ t ∘ Q t; heights per particle antitone → L_p ≥ c; step decrease δ_t → 0.
- δ_t < c/2 + Pair silence ⇒ α ∈ {1,2}, flip; α = 1 ⇒ h_p − h_m ≥ c/2 ⇒ eventually L_m < L_p.
- Pair ⇒ A < K. α=2: A(r,m') ≥ min(A(r,m), −2−K) (Flip silence, A(u,p)=0). α=1: A(r,m') > A(r,p) − K.
- Measure N(q) = #{q' : L_q < L_q'}; bound A_t(r,s) ≥ β − K(N r + N s), β = min(m₀, −2−K).
- Coordinator note: assembly `nonhalt_Zempty` (TermMain.lean) gives IsRun, Visited, heights > 0, ≥ c late,
  ¬Pair ∧ ¬Flip. I will need the successor relation `adjStep U ψ (Γ t) = some (_, Γ (t+1))` — report it.
  λ±² ≠ 1 is discharged by `eig_sq_ne_one` (EigenBounds.lean).
- Now writing ZEmptyEquiv.lean (act M C, Aut-equivariance of adjStep/adjIter).
- ZEmptyEquiv.lean builds (act, bil_aut, adjStep_act, adjIter_act, adjIter_succ', adjIter_run).
- Next: ZEmptyGerm.lean — pencil `pen vp vm σ`, `OneSided l x₀`, EvConst, sign lemma, adjStep/adjIter
  eventually constant along l.
- ZEmptyGerm.lean builds (sign lemma `evConst_pos`, `adjStep_evEq`, `adjIter_evEq`).
- Next: ZEmptyFrame.lean — frame_aut (same Gram ⇒ Aut), covec_eq_of_basis, adjResult_update (perm+update form),
  height-of-update lemmas, pen_aut (Lemma P on the pencil), pen_inj (lp ≠ lm from EigenOK).
- ZEmptyFrame.lean builds. Next: ZEmptyCPlus.lean: `cplus_core` (abstract: one-sided limit of σ_k given,
  limit orbit D j, θ∞-heights permuted, pigeonhole, Y with κ=1, contradiction) and `cplus` (fiber, frames,
  compactness bounds, distinctness, one-sided extraction).
- **Theorem C⁺ proved**: ZEmptyCPlus.lean `cplus` (and `cplus_core`), axioms [propext, Classical.choice, Quot.sound].
- Next: root imports, Tests/Axioms5.lean, check_axioms.sh, commit, checkpoint report.
- Committed 6660b39 (4 ZEmpty files, 891 lines; Tests/Axioms5.lean OK, 12 reports, standard axioms).
- CHECKPOINT reached; Step 1 plan (for after the checkpoint):
  1. ZEmptyChain.lean: from the adjStep run, particle chain Φ t = Γ t ∘ Q t with
     Φ (t+1) = update (Φ t) (s t) (normalize ψ (Φ s − α Φ p)), pivot particle, α = A(Φ s, Φ p);
     Pair/Flip silence transported to particle language (uses adjResult_update with pivot position). ~250 lines.
  2. ZEmptyLate.lean: limits L_q of particle heights, δ_t → 0, late-move classification (α ∈ {1,2}, flip,
     α=1 ⇒ L_s < L_p), positive pairing bound K. ~350 lines.
  3. ZEmptyBound.lean: α=1 / α=2 pairing inequalities, induction A_t(r,s) ≥ β − K(N r + N s), finitely many
     Grams. ~300 lines.
  4. ZEmptyMain.lean: combine with `cplus`. ~80 lines. Total estimate ~900–1100 lines.
  Needs from the assembly: the successor relation adjStep U ψ (Γ t) = some (_, Γ (t+1)).

## Step 1 (after checkpoint; coordinator: successor relation now in nonhalt_Zempty, commit 8ef0bde)
- Writing ZEmptyChain.lean: `PChain` structure (particle chain), `step_data` (one adjStep in particle-ready
  form with Flip silence), `particle_chain` (Q t, s t, p t from the run).
- ZEmptyChain.lean builds (PChain, step_data, particle_chain, pair_particles).
- Writing ZEmptyLate.lean: particle heights antitone, limits `plim`, closeness, `late_move` (real arithmetic,
  α ≥ 3 excluded by Pair), `pchain_late`, `pair_bound` (A < K = 2H²/c² + 1).
- Coordinator: nonhalt_Zempty now gives heights ≥ 0 (not > 0), no genericity, no 2 ≤ n; beacon is
  `beaconOfR U s vp vm` with real s > 0 (AdjNo.lean:68). => switch Late/Bound/Main to `0 ≤` heights and
  generalize `cplus` to real s.
- ZEmptyLate builds (heights ≥ 0 now). cplus generalized to real s, ψ = beaconOfR U s vp vm (builds).
- Writing ZEmptyBound.lean: nAbove, descending induction `pchain_bounded`.
- ZEmptyBound builds (`pchain_bounded`). Writing ZEmptyMain.lean: `zempty_gram_finite`, `zempty_caught`.
- **ZEmptyMain builds**: `zempty_gram_finite`, `zempty_caught`. Next: imports, Axioms5, root build, commit.
- Committed b6033de: Step 1 + main theorem `zempty_caught` (ZEmptyMain.lean); 1413 lines total in ZEmpty*.
  Axioms5: 20 reports, all standard. No gap found in the paper argument (only L_s < L_p is needed at α = 1).
