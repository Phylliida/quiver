# M-A3 journal (Comb/Reroot.lean)

## 2026-11-20 start
- Plan: read BLUEPRINT §3.2, §3.3, §5, §6 G2, §7 S7/S7'/S9; M-A2 journal; PROGRESS M-A1/M-A2;
  Comb/Weyl.lean, Comb/DualSign.lean; PrefixRoot (31-137), ClusterRound (28-160), PrefixFrame,
  LeftEnd (leftEnd), NegPattern.
- Read BLUEPRINT §3.2/3.3/§5/§6/§7, M-A2 journal, PROGRESS, DualSign, PrefixRoot, ClusterRound,
  PrefixFrame, LeftEnd (leftEnd), NegPattern (srcPrefix, srcRound, flipSign, flip_* are there: clean),
  check_dual.py (S7, S7', S9).

## Proof design (step 1)
Induction step of dual_at_prefix (k = ⟨j,_⟩, Γ = Γ_j, R = R_j, Dm = liftD j cols of d(srcPrefix(j+1)++ks)):
* G for leftEnd := relabel σ.symm (gmat (relabel σ R) ((k::ks).map σ.symm)), σ = Tuple.sort (rotKey j).
  hG from gmat_transpose_mul_cmat + seedOf_relabel; hrow from gmat_row_signCoherent_source at the
  relabelled root (σ.symm k is a source there). By leftInv_unique, G ks = Γᵀ Uᵀ Dm (IH), and row k of
  Γᵀ Uᵀ is e_kᵀ (prefix_UΓ_col), so G ks k a = (liftD j d_a)(k).
* Value analysis from (∗) alone + Q upper unitriangular: (liftD j d_a)(k) ≤ 0 unless d_a = [P_k],
  where it is 1. So: ε = +1 ⇒ a unique a0 with d_{a0} = [P_k] (dvec injective) and row k of Dm = e_{a0}ᵀ;
  ε = −1 ⇒ no [P_k] among the d_a, liftD (j+1) = liftD j on them.  Then the PrefixRoot matrix algebra.
* j = n: Γ_n = Φ (U Γ_n = −Uᵀ from dvec_srcRound), R_n = B⁰, ΦᵀUΦ = U ⇒ liftD n d(srcRound++ks)_a = Φ d(ks)_a.
* TS+: undo liftD with (∗) only (injClass i ≥ 0, ≠ 0 at i, so a d-vector equal to it is a projClass).
* TS: TS+ on srcRound.reverse ++ ks, seedOf (l ++ l.reverse ++ ks) = seedOf ks (Seed.mutate_mutate in
  ClusterAlg — check closure), d determined by the seed (eq_dvec_of_bil). Inverting tauD needs: a
  d-vector w = Φ⁻¹[P_i] is excluded by (∗) + (γ) (w ≤ 0 ⇒ [P_i] = [I_i'] ⇒ w = −[P_i']).
  => NO hconn/hwild needed anywhere (deviation: fewer hypotheses).
* Closure of {Comb.DualSign, LeftEnd, NegPattern, ClusterAlg (Seed.mutate_mutate), Mathlib Tuple.Sort}:
  49 QM modules, no forbidden (incl. PrefixFrame, GenSection). OK.
* Naming: copies carry a prime (`seedOf_relabel'`, `srcPrefix_inv'`, `rotKey'`, ...); M-A8 drops the
  primes when the originals are deleted. Users of the originals outside the object layer (for G2):
  CoxConj (rotKey, rotKey_injective, upper_rot, source_rot, srcPrefix_inv), FlipMoves (upper_of_key,
  upper_rot, srcPrefix_inv), Arbor (upper_of_key), SlopeRef (srcPrefix_inv), ChainCore, PrefixFrame.
* Extra (cheap, cleaner): G for leftEnd := gmat R_j (k :: ks) itself, via new
  `gmat_transpose_mul_cmat_of_relabel`, `gmat_relabel`, `gmat_row_signCoherent_of_relabel`.
* Statement form: `(seedOf (seedOf B0 (srcPrefix n j)).B ks).C` as in PrefixRoot/ChainCore (drop-in
  for M-A7), not `mutateSeq (srcPrefix n j) B0` (seedOf_B is simp, so either converts).
Step 2: write Comb/RerootA.lean (part a).
* RerootA.lean drafted (~430 lines). Compiling with lake env lean (first pass).
* RerootA.lean compiles clean (lake env lean, 7 s) after: `omit hup in` for root_isSkew; `_hup` in
  companion_eq_sub' (unused, kept for signature compatibility with the original).
Step 3: write Comb/Reroot.lean (part b): liftD/tauD/tauInvD, liftD value lemma, dual_at_prefix,
  liftD_dvec_srcRound_append, TS+, seedOf_append_reverse_append, dvec_eq_of_seedOf_eq, TS, srcRep'
  iterates, S9 corollary (gmat_root_row_of_dual helper shared with the induction).
* Reroot.lean drafted (~500 lines). Compiling (first pass).
* Reroot.lean: the dual_at_prefix induction compiled on the first pass. Fixes: `subst` -> `rw` in TS;
  `srcPrefix n (j+1) = (srcRound n).take (j+1)` for take_append_drop in the S9 corollary; unused simp
  args. Now clean with lake env lean.
Step 4: lake build QuiverMutation.Comb.Reroot; axioms of all constants of both modules; closure;
  grep sorry/admit/native_decide/axiom; name clashes.
* lake build QuiverMutation.Comb.Reroot OK, no warnings in Comb/. RerootA 465 lines, Reroot 624 lines.
  Axioms: RerootA 57 constants, Reroot 53 constants, all ⊆ standard three. Closure: 51 QM modules,
  none forbidden (incl. PrefixFrame, GenSection). No sorry/admit/native_decide/axiom. Name clashes:
  none (import QuiverMutation + Comb.Reroot together loads fine; PCRE grep over lean/ for all 64 names).
Step 5: numerical pre-checks S7, S7', S9 (check_dual.py), plus scratch check that TS/TS+ hold for
  disconnected / finite-type B0 (no hconn/hwild).
* check_dual.py seed 31 (200 cases, len ≤ 12, ranks 3–5) and seed 32 (300 cases, len ≤ 10, ranks 2–3,
  many finite/disconnected B0): S0–S9 all 0 failures (S7/S7'/S9: 790 + 762 checks each).
* Decision: prefix_gram / moveInv_prefix NOT copied (F2 does not use them; only ChainCore (M-A7) does).
  Probe for G2: does CoxConj compile with `import Comb.RerootA` instead of PrefixRoot + primed names?
  (scratch copy only; no project file edited).
* CoxConj probe: compiles unchanged except `import Comb.RerootA` (for PrefixRoot) + 13 renames
  (rotKey', rotKey'_injective, upper_rot', source_rot', srcPrefix_inv'). Recipe for G2/M-A8.
* Adding for M-A4: tauD_tauInvD_dvec, tauInvD_tauD_dvec (mutually inverse on d-vectors),
  seedOf_revRep_append_B.
* Docstrings rewrapped (≤ 100 chars); rebuilding with lake + final axiom/closure re-check.
* Final: lake build QuiverMutation.Comb.Reroot OK (no Comb warnings); RerootA 57 + Reroot 56
  constants all standard axioms; closure 51 QM modules, none forbidden; no sorry/admit/native_decide/
  axiom; no clash (import QuiverMutation + Comb.Reroot loads). PROGRESS.md M-A3 section appended.

## Result (2026-11-20)
`lean/QuiverMutation/Comb/RerootA.lean` (465 lines) + `lean/QuiverMutation/Comb/Reroot.lean`
(647 lines) = 1112 lines (blueprint estimate 700–1300; G2 fallback threshold 2.6k). Cumulative
M-A1–M-A3 = 467 + 493 + 1112 = 2072 lines. No statement turned out false; check_dual.py S7, S7', S9
0 failures (seeds 31, 32).

**Gate G2: (TS+) `dvec_srcRound_append` and (TS) `dvec_revRound_append` are proved axiom-free**,
hypotheses `IsSkew B⁰`, `UpperLabelled B⁰` only.

### Deviations from the blueprint's M-A3 sketch
1. No `hconn`/`hwild` anywhere (blueprint: on `dual_at_prefix` and F2). Undoing `liftD n` needs only
   (∗) (a `d`-vector equal to `[I_i]` is nonneg and nonzero, so a `[P_i']`), not `pF`; inverting
   `tauD` needs only (∗) + (γ) (`exists_eq_neg_projClass_of_coxeter_eq`), not `tclass_nonneg'` /
   `tclass_inj`. Valid for finite and disconnected `B⁰` too (numerically: ranks 2–3, seed 32).
2. Root exchange matrix written `(seedOf B0 (srcPrefix n j)).B` (as in `PrefixRoot.lemmaD_prefix`
   and ChainCore's `sign_at_prefix`), not `mutateSeq (srcPrefix n j) B0`; `seedOf_B` converts.
3. `leftEnd`'s family is the true `G`-matrix relative to `r_j`, `G ks = gmat R_j (j :: ks)`, via
   new `gmat_transpose_mul_cmat_of_relabel` / `gmat_relabel` (M-A2 advice suggested the
   un-relabelled gmat of the relabelled root; same thing by `gmat_relabel`, cleaner statement).
4. The left-end sign: only row sign-coherence comes from the relabelled root; the value of the row
   (`≤ 0`, except `1` at a `d`-vector `[P_j]`) comes from (∗) at the initial root and `Q` upper
   unitriangular (`liftD_dvec_apply`). No translation of relabelled `d`-vectors was needed.
5. S9 stated as "has a positive entry iff" (`gmat_root_row_pos_iff_round`); with row
   sign-coherence and invertibility this is the blueprint's "nonnegative iff".
6. `prefix_gram` (CoxConj) and `moveInv_prefix` (PrefixFrame) not copied: F2 does not use them.
   Scratch probe: CoxConj compiles verbatim against `Comb.RerootA` after swapping
   `import QuiverMutation.PrefixRoot` for `import QuiverMutation.Comb.RerootA` and 13 renames
   (`rotKey'`, `rotKey'_injective`, `upper_rot'`, `source_rot'`, `srcPrefix_inv'`).
7. Additions: `cmat_srcRound`, `srcRep'` + iterates, `tauD_tauInvD_dvec`, `tauInvD_tauD_dvec`,
   `seedOf_revRep_append_B`, `seedOf_append_reverse_append`, `dvec_eq_of_seedOf_eq`,
   `dvec_injective`, `projClass_injective`, `injClass_injective`, `isRealRoot_projClass` (re-derived
   from Weyl; `ProjRoots.projClass_isRealRoot` is not in the closure), `gmat_root_row_eq`,
   `gmat_root_row_pos_iff`, `gmat_root_row_of_dual`.
8. `dvec_srcRound'` states `-injClass B0 j` (defeq to the original's `-(companionInv B0 *ᵥ simple j)`);
   `companion_eq_sub'` keeps the unused `hup` as `_hup` for signature compatibility.

### G2: what M-A4+ will need to edit (user approval required)
* M-A4: `TauShift.lean` (imports `ClusterStab`; `tauShift` goes through `tauShift_of_cluster`) must
  be re-proved from a new `Comb/TauShift.lean`; `SignStable`, `TheoremBT2`, `Discharged` rewired.
* Import-level (needed before deleting the object layer in M-A8): `CoxConj` imports `PrefixRoot`
  only for 5 model-free names (probe above); `FlipMoves` (upper_of_key, upper_rot, srcPrefix_inv),
  `Arbor` (upper_of_key), `SlopeRef` (srcPrefix_inv; imports PrefixFrame), `ChainCore`
  (seedOf_relabel, exchange_of_relabel, upper_rot, companion_eq_sub, moveInv_prefix) use originals.
  `PrefixFrame.prefix_coord_nonneg` takes a `ClusterModel` and must move out (M-A7).

### Advice for M-A4
* Use `dvec_revRep_append` (`d((srcRep' n m).reverse ++ ks) = tauInvD^[m] d(ks)`) and
  `seedOf_revRep_append_B`; `srcRep` itself lives in `ClusterRound` (forbidden), so state the new
  stabilization with `srcRep'` (same definition; M-A8 can unify).
* Stabilization needs wildness (in finite type `tauInvD` orbits are periodic, e.g. A₁:
  `[P_0] ↦ -[P_0] ↦ [P_0]`): after `[P_i] ↦ -[P_i]` the orbit is `-Φ^{-m}[P_i] = -tclass (-m) i`,
  which is `≤ 0` and never a `[P_j]` by `tclass_nonneg'`.
* `tauD_tauInvD_dvec` / `tauInvD_tauD_dvec` give the inverse relations on `d`-vectors without case
  analysis; `tauD_neg_projClass`, `tauD_of_not`, `tauInvD_projClass`, `tauInvD_of_not` unfold.
* Linear algebra `stable_C` from `stable_dvec`: copy `SelectExists.stable_C_of_dvec` (model-free).
