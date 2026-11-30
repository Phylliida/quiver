# TRIM: two further trims of the slim quivers (T1, T2)

2026-11-30. Starting point: `Tang/InstanceS.lean`, `N = 50·mT + 52` with `mT = (2k+4)(r+1)`.
Journal: `journal-T.md`; scratch: `lean/scratch-ST/`.

## Result

| trim | change | effect |
|---|---|---|
| **T2** | **two triangles in total**, shared by all frozen vertices (one positively, one negatively attached), instead of two triangles per frozen vertex | `N = 38·mT + 34` |
| **T1** | the two padding generators play the roles of `t₀, s₀`: a presentation on `K = k+1` generators uses Tang's free group on `Gen k` (`x, pad₀, pad₁, t_i, s_i`, `i < k`), with `a₀ ↦ pad₀·pad₁`, `a_{i+1} ↦ t_i s_i` | `mT = (2K+2)(r+1)` |
| T1+T2 | | `N = 38·(2K+2)(r+1) + 34`; two-generator presentations: `N = 228(r+1) + 34`, i.e. `912q + 718` for `q` quadruples |

| instance | now (A or AB(C)) | T2 | T1 | T1+T2 |
|---|---|---|---|---|
| ⟨a⟩ (K=1, r=0) | 352 | 262 | 252 | **186** |
| ℤ² (K=2, r=1) | 852 | 642 | 652 | **490** |
| S₃ (K=2, r=3) | 1,652 | 1,250 | 1,252 | **946** |
| Antihydra (ABC, q=42) | 68,452 | 52,018 | 51,352 | **39,022** |
| K211 (ABC, q=1278) | 2,046,052 | 1,554,994 | 1,534,552 | **1,166,254** |
| K215 (ABC, q=1302) | 2,084,452 | 1,584,178 | 1,563,352 | **1,188,142** |
| universal (AB) | 2,498,036,833,252 | 1.90·10¹² | 1.87·10¹² | **1,423,880,994,958** |

## T2: why one triangle per frozen vertex fails, and why two triangles in total work

**What Prop 7.1 (`unfreeze_forward`) uses about the anchors.** Let `v` be the column that is 0 on old
indices and constant on the anchors.
1. *Good start*: `v ≥ 0`, `M v = 0`, and `Inc` everywhere: every anchor vertex has positive budget.
2. *Endpoint* (`zero_of_ker_attach`): a linear combination of the target's kernel equations over one
   anchor component `C` kills all `C`-columns and leaves `−(Σ_f c_f w_f)` on the frozen columns.
   Hence `w_f = 0` (with `w ≥ 0`).
3. *Charge* (`TriInv`): `Σ_{j∈C} B(f,j) v(j) = c_f > 0` is conserved by non-frozen mutations
   (`restricted_charge`). At the first frozen letter `f`, budget(f) ≥ `c_f > 0` while `v(f)` must stay 0.
   That is a contradiction, so no frozen letter is ever mutated.
4. *Old block*: mutations at anchors do not change old entries.

**One anchor component per frozen vertex is impossible with this argument.** Fix a component `C` attached
to `f`. Its block restricted to `C` has a 1-dimensional kernel spanned by `v_C`, because each vertex needs
positive budget, so `|C| ≥ 3` and `C` is an oriented triangle. The functional in step 2 must annihilate the
`C`-columns, so it is proportional to `v_C`. It therefore pairs with `f`'s column to `−(M v)(f)|_C`. If `C` is
the only component at `f`, the kernel condition of step 1 forces `(Mv)(f) = Σ_C … = 0`, so step 2 yields
nothing. Concretely, with one triangle attached at two vertices with weights `+G` and `−G`, `w(f) = 1`,
`w = (1, 1, 0)` on the triangle satisfies all triangle equations. Variants with a doubled return edge, or any
3-vertex anchor, fail the same way. Hence **two components** are needed for each frozen vertex, one with
charge `+c_f` and one with charge `−c_f`.

**But the components can be shared by all frozen vertices.** Take two triangles `T₊, T₋`, each the oriented
3-cycle of weight `W`. Attach **every** frozen `f` to vertex 0 of `T₊` with weight `+c_f` and to vertex 0
of `T₋` with weight `−c_f`, where `c_f > 0`. Then:
1. `v = 1` on the 6 anchor vertices is a kernel vector: `c_f − c_f = 0` at `f`, and cycle rows sum to 0.
   `Inc` holds because the budget is `≥ W ≥ 2`.
2. Summing the target's kernel equations over `T₊` gives `Σ_f c_f w_f = 0`. With `w ≥ 0` and `c_f > 0`, every
   `w_f = 0`.
3. The charge `Σ_{j∈T₊} B(f,j) v(j) = c_f` is conserved. `restricted_charge` at `k ∈ T₊` only needs the
   neighbours of `k` outside `T₊` to have `v = 0` (the frozen vertices) or entry 0 (`T₋` and the old active
   vertices).
4. Invariant **proportionality**: on the anchors, each frozen row is `c_f·ρ` for a common row `ρ`. Mutation at
   an anchor `k` sends `ρ ↦ ρ'` because `corr(c·x, y) = c·corr(x, y)` for `c ≥ 0` (`corr_mul_mul`).
   Frozen–frozen entries change by `corr(c_f ρ_k, −c_g ρ_k) = c_f c_g · corr(ρ_k, −ρ_k) = 0`. So the old block
   still changes only by old active letters. Old active vertices never become adjacent to anchors.

**Gcd separation (Q6).** Take `c_f = 4 p_f Q` and `W = 4Q`, with `Q > K*` and `Q ∉ range p`.
- Frozen rows keep gcd `4p_f`: the scaled entries are multiples of `4p_f`, the anchor entries `±4p_fQ` are
  multiples of `4p_f`, and `RowHyp.fr` supplies an entry `±4p_f`.
- Every anchor row has gcd `4Q`.
- Old active rows have gcd `≤ K* < 4Q`.

Hence old indices go to old indices and frozen indices are fixed, as in `gMutEquiv_M7G_iff`. The condition
`p_f ≠ p_g²` is no longer needed. Instance: `Q = K* + 2(2mT+4) + 1`, the integer just above the range of `pT`.

Size: `|Kp| + |GadS| + |Fr| + 6 = 4mT + (32mT+24) + (2mT+4) + 6 = 38·mT + 34`.

## T1: the paddings as `t₀, s₀`

The paddings exist only so that the normals of `[], x, pad₀, pad₁` give FrameHyp's spanning condition.
`mem_N_iff_mem_M` needs every generator of `F` in `𝒯`, and that is why the products `pad·R_j` cost
`2(r+1)` normals. Instead of removing the pads from `F`, make them do the work of `t₀, s₀`. For a
presentation on `K = k+1` generators (`rels : List (Word (k+1))`), keep Tang's `Gen k`, `gmat`, `phi`,
`phi_injective`, `allGens k = [x, pad₀, pad₁, t_i, s_i]`. Then:
- substitute `substP : a₀ ↦ pad₀ pad₁`, `a_{i+1} ↦ t_i s_i`;
- `𝒯ᴾ = allGens ∪ substP(rels) ∪ allGens·substP(rels)`, and `gListᴾ = [] :: 𝒯ᴾ`. Positions 0–3 are still
  `[], x, pad₀, pad₁`, so `frameHyp_vTP` is the committed `frameHyp_vT` proof;
- `mTP = 1 + (2k+3) + r + (2k+3)r = (2k+4)(r+1) = (2K+2)(r+1)`.

Membership (Q9) carries over with `substP`. `mem_N_iff_mem_M` only needs `of_mem_Tset`, which still holds
since `allGens` covers `Gen k`. In (⟹) the relators are central. In (⟸), the permutation representation `χ`
is the old one up to relabelling: `pad₀ ↦ T_{a₀}`, `pad₁ ↦ T_{a₀}·a₀`, `t_i ↦ T_{a_{i+1}}`,
`s_i ↦ T_{a_{i+1}}·a_{i+1}`, `x ↦ swap`. The matrix part (`Lhat`, `faithful_A/B`, `Smat`) is reused
verbatim. Presentations need `K ≥ 1` generators, which is no restriction since every presentation we use
has `K ≥ 1`.

## Lean plan (all new files)

| file | content | lines (est.) |
|---|---|---|
| `Tang/UnfreezeShared.lean` | `Anc = Bool × Fin 3`, `attach2 B c W`, `Good`/`Inc` at start, `zero_of_ker_attach2`, `AncShape` (proportionality) + preservation, charge invariant, `oldBlock_gmutate2`, `unfreeze_forward2`, `unfreeze_backward2` | 450 |
| `Tang/Q6Shared.lean` | `M7G2 B p Q = attach2 (scale (lamG p) B) (4 p_f Q) (4Q)`, row gcds, `gMutEquiv_M7G2_iff` (reuses `RowHyp`, `MutEquivFixG`, `mutEquivFixG_scale_iff`) | 200 |
| `Tang/InstanceT.lean` (part 1) | numbering `eTTg m` with `NTTof m = 38m + 34`; T2-only instance `quiverOfS2` for any `rels`, `isTrivial_iff_mutEquivS2` | 150 |
| `Tang/WordsNP.lean` | `substWP`, `commWP`, `TWP`, `gListP`, `mTP`, `vTP`, bridges, `frameHyp_vTP`, `mTP_eq` | 150 |
| `Tang/MembershipNP.lean` | Q9 for `substP` (copies of the private permutation-representation lemmas, `chiP`, `isTrivial_iff_mem_NP`, `mem_M_iff_reflP`, **`isTrivial_iff_reflP`**, `LTP_mul_inv`) | 450 |
| `Tang/InstanceT.lean` (part 2) | T1+T2 instance `quiverOfT` (`rels : List (Word (k+1))`), **`isTrivial_iff_mutEquivT`**, `NTT_eq : NTT rels = 38·mTP + 34`, `mTP = (2(k+1)+2)(r+1)`, `#eval` sizes for ⟨a⟩, ℤ², S₃ | 150 |
| `Exec/PerProgramT.lean` | closed forms for the two-generator instances (`912q + 718`), Antihydra/K211/K215 numbers as theorems (statements via `twoGenRels`, which is on `Word (1+1)`) | 100 |

Total ≈ 1,650 lines. Order: T2 first (independent of T1, larger gain), then T1, then the combination.
Risks: the proportionality invariant needs `∃ ρ` bookkeeping (the T2 proofs follow `Unfreeze.lean` line by
line). T1's Membership copy is long but mechanical. The private lemmas of `Membership.lean` must be copied,
since `private` is not importable.

## Handoff (2026-11-30, after milestone 3)

**Done (committed or ready):**
- `Tang/UnfreezeShared.lean` (milestone 1, committed 6f12e5d). It contains `Anc`, `attach2 B c W`,
  `unfreeze_forward2` (hypotheses: `c f > 0` and even, `W ≥ 2` and even, `hold`, `hfr`), and
  `unfreeze_backward2`.
- `Tang/Q6Shared.lean` (milestone 2):
  - `cQ p Q f = 4 p_f Q`, `M7G2 B p Q = attach2 (scale (lamG p) B) (cQ p Q) (4Q)`;
  - row gcds and `gMutEquiv_M7G2_iff` (needs `RowHyp B Kst`, `RowHyp B' Kst`, `2 ≤ Kst`, `p` injective,
    `Kst < p f`, `Kst < Q`, `p f ≠ Q`);
  - the slim specialisation `M7S2 S E p Q d = M7G2 (M6S S E d) p Q`;
  - `rowOrbit_iff_mutEquivS2`, **generic in `Kst`** via `hrow : ∀ d, RowHyp (M6S S E d) Kst`. This is
    what the coordinator asked for, so that the bit-size track can plug in `Kst = 4`. There is also
    `rowOrbit_iff_mutEquivS2_Kstar` with `Kst = Kstar E`.
- `Tang/InstanceS2.lean` (milestone 3; it was planned as "InstanceT part 1" and is a separate file so
  that part 2 can be the new file `Tang/InstanceT.lean`):
  - `I7S2 K R P = I6S K R P ⊕ Anc`, `eAnc`;
  - generic in `m`: `NTTof m`, `NTTof_eq : NTTof m = 38 m + 34`, and the numbering
    `eTTg m : I7S2 (Fin m × Bool) V4 (PG m) ≃ Fin (NTTof m)`;
  - `QT rels = Kstar (ET rels) + 2(2mT+4) + 1`, `QT_gt`, `pT_ne_QT`;
  - `NTS2`, `NTS2_eq`, `eTS2`, the computable `quiverOfS2`, `quiverOfS2_skew`, and
    **`isTrivial_iff_mutEquivS2`** (T2 for every presentation);
  - checks: `NTS2 [] = 262` and `NTS2 s3Rels = 1250`, by `rfl` and `#eval`. A smoke test of anchor
    entries is noted at the end of the file. Anchors are the last 6 indices: `(false, i)` at `N − 6 + i`,
    `(true, i)` at `N − 3 + i`.

**Next steps (exact)** for milestones 4–6 (fresh agent):

4. **`Tang/WordsNP.lean` + `Tang/MembershipNP.lean` (T1, milestone 4).** Before starting, check the
   bit-size track's new files (`Tang/FrameG.lean`, `FrameP.lean`, `PingPongN.lean`, `LetterRep.lean`,
   `MembershipN.lean`, by another agent). They may already generalise Membership, in which case T1
   should build on them instead of copying `Membership.lean`. Presentations `rels : List (Word (k+1))` on
   Tang's `Gen k`, with `substWP : a₀ ↦ pad₀ pad₁, a_{i+1} ↦ t_i s_i`. Define `TWP rels` as
   `(allGens k).map … ++ rels.map substWP ++ allGens × substWP rels`, and `gListP = [] :: TWP`.
   - `frameHyp_vTP` is a copy of `frameHyp_vT`: positions 0–3 are again `[], x, pad₀, pad₁`.
   - `mTP_eq : mTP rels = (2k+4)(1+r)`.
   - MembershipNP: copy `Membership.lean`. Replace `subst k` by `substP`, and `TW`/`Tset`/`Nsub`/`Msub`/
     `wOf` by their `P` versions. Copy the `private` lemmas (`crep`, `cT`, `cTperm`, `cTL_sq`, …), because
     private declarations cannot be imported. `chiGenP`:
     `x ↦ swapB`, `pad 0 ↦ actHom (cTperm (ai 0))`, `pad 1 ↦ actHom (cTperm (ai 0) * toPerm (ai 0))`,
     `t i ↦ actHom (cTperm (ai i.succ))`, `s i ↦ actHom (cTperm (ai i.succ) * toPerm (ai i.succ))`.
     The matrix part (`Lhat`, `faithful_A/B`, `Smat`, `refl_vec2`) is public; reuse it.
     The goal is `isTrivial_iff_reflP`, plus `LTP rels u := Lam (wmat (commWP u)) 1` with
     `LTP_mul_inv` and `LTP_inv_mul`.
5. **`Tang/InstanceT.lean` (new file, milestone 5).** Reuse the numbering `eTTg (mTP rels)` and `NTTof` of `InstanceS2.lean`.
   Instantiate with `KTP`, `ETP`, `XTP`, `YTP`, `pTP`, `QTP` (copies of
   `Instance.lean`'s with `vTP`/`mTP`; `QTP` as `QT` in `InstanceS2.lean`), define `quiverOfT`, prove **`isTrivial_iff_mutEquivT`** (as `isTrivial_iff_mutEquivS2`, with
   `rowOrbit_iff_mutEquivS2_Kstar (slimG (mTP rels) _) (ehyp_Emat (vTP rels) (frameHyp_vTP rels)) …`, or the
   generic-`Kst` version), then
   `NTT_eq : NTT rels = 38 * mTP rels + 34` and `mTP = (2(k+1)+2)(r+1)`.
   `#eval` for ⟨a⟩ (186), ℤ² (490), S₃ (946).
6. **`Exec/PerProgramT.lean` (milestone 6).** `twoGenRels` produces `Word 2 = Word (1+1)`, so T1 applies directly.
   Closed form `N = 912 q + 718`. Antihydra 39,022, K211 1,166,254, K215 1,188,142 as theorems via
   `quads_length`/`simStd_quads_length` and `presRels_length`, in the style of `PerProgramS`.

**Pitfalls:**
- `M7S2` lives on `I6S K R P ⊕ Anc`, not on `I7S`.
- Use `Equiv` numberings built only from `finSumFinEquiv`/`finProdFinEquiv` (computable, `O(1)`).
- `Q6Shared` statements take `Kst` as a parameter; keep it that way (the bit-size track will plug in
  `Kst = 4`).
- In `UnfreezeShared`, `ChargeInv.mut` takes `h : ChargeInv …` as its first explicit argument, so field
  notation works.
- `corr_mul_mul` needs `0 ≤` on both factors. Use `simpa using corr_mul_mul (hc f) zero_le_one …` to
  get `corr (c * x) y = c * corr x y`.
- Do not touch `Tang/FrameG.lean`, `FrameP.lean`, `PingPongN.lean`, `LetterRep.lean`,
  `MembershipN.lean` (another agent is working on them).
