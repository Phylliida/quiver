# M3 journal (extensions, Happel–Ringel, L 4.1, Hom-Ext acyclicity)

## 2026-11-19 — start
- Read BLUEPRINT (§1, §2.4, §4, §5 M3–M6), PROGRESS (M1, M2 interfaces), descent.md §5, ST/*.lean.
- Checked sources: Hubery 0812.1475 Prop 4 (Riedtmann–Schofield), Cor 5 (Happel–Ringel), Cor 6;
  BRT three-mutations 1005.0276 Lemma 1.3 (a)–(f), Thm 1.4 (acyclic; its proof cites (e) where (d)
  is meant); ST main.tex Lemma 4.1 (`onlyone`), §4.1 mutation triangles (universal maps
  `X_i → X_{i+1}^h`, `X_i^h → X_{i+1}` for k = 0).

### Plan (proof design, decided before coding)
- **HR without pushouts / Krull–Schmidt.** General lemma A ("left-minimal"): `homDim X X = 1`,
  `extDim1 T X = 0`, `u : X → T` with `∀ φ ∈ End T, φ ∘ u = 0 → φ = 0` ⇒ `u` mono or epi.
  Proof: `I = im u`, `η = [0 → I → T → C → 0]`. `π_*` onto ⇒ `η = π_* ξ`; `Ext¹(T,X) = 0` ⇒
  `ξ = connPre φ = -φ_* η`; `φπ = c·id`. `c ≠ 0` ⇒ `π` mono. `c = 0` ⇒ `e = πφ`, `e² = 0`,
  `η = -e_* η = e²_* η = 0` ⇒ split, `ψ = σ g` has `ψ u = 0` ⇒ `ψ = 0` ⇒ `g = 0` ⇒ `u` epi.
  Dual lemma B ("right-minimal") with `ε = [0 → K → T → I → 0]`, `ι^*`, `connPost`.
- HR = lemma A with `T = Y` (minimality from `End Y = k`, `f ≠ 0`).
- Riedtmann–Schofield: `univMapOut = Σ incl_c ∘ b_c : X → Y^h` is left-minimal (End Y = k, `b`
  basis), lemma A; `univMapIn = Σ b_c ∘ proj_c : X^h → Y` right-minimal, lemma B. Needs only
  `End X = End Y = k` and `Ext¹(Y, X) = 0` (blueprint hypotheses are stronger; keep both forms).
- L 4.1: HR + right exactness (needs only `Ext¹(F,E) = 0`).
- Acyclicity: arrow types M (mono, a<b), E (epi, a<b), X (Ext, b<a); BRT L 1.3 (a)–(e); then
  invariant `NF a b := M a b ∨ (M? a p ∧ X⁺ p b) ∨ (M? a p ∧ X* p q ∧ E q b)` closed under appending
  an arrow; `NF a a` impossible (rotation handled by (a),(d),(e) at the wrap-around). No minimal
  cycles / list surgery. L 1.3(a) via dimension vectors + `euler_general` (no inverse morphisms).
- Universal extensions from cocycles (`E_i = Y_i × X_i`, `f = inl`, `g = snd`, section `inr`).

## Progress
- Ext1.lean part 1 BUILDS (~480 lines): morphism algebra (comp_zero, comp_sum, ...), extPost_zero,
  extPre_zero, dim helpers (exists_ne_zero_of_homDim_ne_zero, dimv_le_of_injective/surjective,
  HomSp.eq_smul_id), mono_or_epi_of_leftMin / _rightMin, mono_or_epi (HR, blueprint statement),
  hom_eq_zero_or_ext_eq_zero(_of_ext), powProj/powIncl + ext lemmas, univMapIn/univMapOut with
  universal properties (homPost/homPre surjective, bijective with End = k), minimality, RS
  (blueprint form + weaker `_of` form).
- Pitfall: `rw [map_sum]` on `(X.pow p).V i` fails (instance mismatch); use `LinearMap.pi_ext`.
- Next: cocycle extensions + universal extensions; then acyclicity (NF invariant).
- Part 2 BUILDS (~750 lines): finrank_eq_of_exact_inj/surj, cocycleRep/cocycleSES
  (+ cocycleSES_extClass = mk η, no sign; split iff; exists_ses_extClass), extBasis/extLift,
  univExtR (0 → Y → U → X^e → 0) / univExtL (0 → Y^e → U → X → 0), connecting maps onto
  (bijective with End = k), homDim_univExtR/L, extDim1_univExtR/L (= e · Ext¹(X,X) / e · Ext¹(Y,Y)).
- Next: acyclicity section (MArr/EArr/XArr, NF invariant).
- Part 3 BUILDS: acyclicity (HomExt.MArr/EArr/XArr, NF invariant, homExt_acyclic,
  IsExcSeq.homExt_acyclic), SES.euler_post/pre, IsExc.dimv_ne_zero, finrank_le_of_exact_*,
  pushout/pullback maps. File ≈ 1020 lines.
- Axioms: 114 decls (scratchpad/m3/Ax.lean) all [propext, Classical.choice, Quot.sound]; forbidden
  modules not in closure.
- M4 probe (scratchpad/m3/M4probe.lean): epi case of L_A B (Hom/Ext vanish, kernel exceptional)
  compiles in ~40 lines from the new API.
- PROGRESS.md M3 section appended. DONE.
