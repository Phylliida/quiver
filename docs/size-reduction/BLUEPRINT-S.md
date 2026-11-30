# BLUEPRINT-S: much smaller quivers for Tang's theorem

Design document, 2026-11-30. Context: `NOTE.md` (this directory). Probes: `lean/scratch-S/`.
Everything here goes into **new files**. The only committed file that may be touched is `lean/lakefile.lean`,
and only to add one `lean_exe` line (milestone S-A5, optional).

Notation. `q` = number of modular-machine quadruples, `r` = number of relators, `k` = number of generators,
`mT` = number of reflection normals (`Tang.mT`), `N` = number of vertices of the final quiver.

---

## 0. Summary

| | holds? | how it is proved | effect |
|---|---|---|---|
| **(A)** slim gadgets | **yes** | marker–marker entries are invariant under every pair move (Lemma A.1, 25 lines, compiled in `Probe3.lean`); (⟸) clears the remaining frozen–frozen entries with gadgets of the slim set only; (⟹) lifts a slim equivalence to the committed full one (locality T7); Q6 runs on a generic version of `gMutEquiv_M7_iff` | `N = 16mT² + O(mT)` becomes `N = 50 mT + 52` (unordered gadget pairs; the ordered variant gives `82 mT + 76`) |
| **(B)** two generators | **yes**, route **B1** | Higman–Neumann–Neumann HNN embedding `G ↪ ⟨a, t⟩`, with the relator count unchanged; freeness of the two associated subgroups goes through a map to the committed `WordProblem.G = F(ℤ²) ⋊ ℤ²`, with no ping-pong (compiled in `Probe2.lean`); Mathlib `HNNExtension.of_injective` | `k = q + 4` becomes `k = 2`; `mT = (2q+12)(4q+3)` becomes `mT = 32 q + 24` |
| **(C)** standard TMs | **yes** | write and move happen in one modular step from both the normal and the mirrored form, so there are no back states and no TM0 split; the cleanup is the one of `Simulate.lean` | `q = (9Q+2)(nS+1)` becomes `q = (2Q+2)(nS+1)` (here `Q` counts every state of the standard table) |

All three combined: **`N = 3200 (Q+1)(nS+1) + 1252`** for a standard machine with `Q` states and `nS` symbols.

| machine | now | (A)+(B)+(C) |
|---|---|---|
| Antihydra (6 states) | 882,867,421,892 | **68,452** |
| K211 (`zfTable`, 212 states incl. halt label) | 1,106,473,906,422,867,260 | **2,046,052** |
| K215 (`zfTable215`, 216 states incl. halt label) | 1,192,230,258,481,367,372 | **2,084,452** |
| universal (TM0, nQ = 416,006, nS = 1250; (C) n/a) | ≈ 6.08·10³⁹ | **2,498,036,833,252** with (A)+(B) |

The full table (all 8 combinations) is in §5.3. Plan size: about **2,960 new lines** in 13 milestones (≈ 2,120 for the 9 core ones). The A, B and
C tracks are independent and can run in parallel (§6). The main risks are the case analyses in the lifting lemma
and in the slim exporter (§7). There are no open mathematical gaps.

---

## 1. The current pipeline and where the size comes from

TM table `T` → modular machine `simMachine T` (`WordProblem/Simulate.lean`, `q = (3nQ+2)(nS+1)`) →
Aanderaa–Cohen presentation `presRels` (`WordProblem/Presentation.lean`: generators `t, x, y, r_j (j < q), k`,
so `k = q + 4`; relators `[x,y]`, 3 per quadruple, `[k,t]`, `[k,r_j]`, so `r = 4q + 2`) → Tang's set
`𝒯 = allGens ∪ substW(rels) ∪ allGens × substW(rels)` (`Tang/Words.lean`; `|allGens| = 2k + 3`), so
`mT = (4 + 2k)(1 + r)` (`Exec/PerProgram.lean: mT_eq`) → the row-orbit instance `KT = Fin mT × Bool`,
`Kp = KT × Bool` (`4 mT` main vertices), `Fr = KT ⊕ V4` (`2 mT` markers, 4 data rows) → `M6` with
**one 4-vertex gadget for each ordered pair of frozen indices** (`Gad = (Fr × Fr) × Fin 4`, `4(2mT+4)²`
vertices, including the unattached diagonal pairs) → `M7` = scaled `M6` plus 2 triangles per frozen index
(`6(2mT+4)` vertices). Hence (`Tang/Instance.lean: NT`, `Exec/PerProgram.lean: ntOf`)

    N = 4mT + 4(2mT+4)² + (2mT+4) + 6(2mT+4) ≈ 16 mT² ≈ 16·(8q²)² = 1024 q⁴.

The three reductions attack the three factors: (A) `16mT² → 50mT`, (B) `mT ≈ 8q² → 32q`, (C) `q` by a factor of
about 4.5.

---

## 2. Reduction (A): gadgets only where frozen–frozen entries can change

### 2.1 Statement

A **slim gadget set** for `Fr K R = K ⊕ R` is a finite type `P` with a map `ends : P → Fr × Fr` such that
1. `ends` is injective and `(ends p).1 ≠ (ends p).2`;
2. (cover) for all frozen `f ≠ g` that are not both markers, `(f, g)` or `(g, f)` is in the range of `ends`;
3. (touch) every frozen index is an end of some `p`.

`M6S` is the principal submatrix of `M6 E d` on the main component, the gadgets `(ends p, i)` and all
frozen indices. **Theorem A.** For `EHyp E` and data `X, Y`:
`MutEquivFixS (M6S E X) (M6S E Y) ⟺ RowOrbit (Dof E) X Y`. After scaling and triangles (Q6), the same holds
for the ordinary mutation equivalence of the slim final quivers.

For the instance, `P = (KT × V4) ⊕ Fin 6`: marker–data pairs `(s, c)` plus the 6 unordered data–data pairs.
That gives `4(8mT + 6)` gadget vertices instead of `4(2mT+4)²`.

### 2.2 Paper proof

Throughout, `B` is a skew matrix on `I6 = (Kp ⊕ Gad) ⊕ Fr`, and `corr x y = x⁺y⁺ − (−x)⁺(−y)⁺`. Then
`corr 0 y = corr x 0 = corr x (−x) = 0`.

**Lemma A.1 (marker–marker invariance).** Suppose `Shape E B σ d` holds and `E` is skew. The pair move at `s`
(mutate `k = σ⁻¹(s,0)`, then `j = σ⁻¹(s,1)`) leaves every entry `B(mk s₁, mk s₂)` unchanged.

*Proof.* `B k j = B j k = 0`, since this is the `(s,s)` block of `B0` and `E_ss = 0`. For `x = mk s₁` and
`y = mk s₂` (neither is `k` nor `j`), the two-mutation formula (`gmutate_pair_off`) gives
`B'(x,y) = B(x,y) + corr(B(x,k), B(k,y)) + corr(B(x,j), B(j,y))`.
By `Shape.mark`, `B(mk s', kp k) = mkRow s' (s,0) = 4[s = s']` and `B(mk s', kp j) = −4[s = s']`; by skewness
`B(kp k, mk s'') = −4[s = s'']` and `B(kp j, mk s'') = 4[s = s'']`. If `s ≠ s₁` or `s ≠ s₂`, a factor vanishes in each
`corr`. If `s₁ = s₂ = s`, the corrections are `corr(4,−4) = corr(−4,4) = 0`. ∎
(Lean: `mm_pairMove`, compiled, §2.3.)

**Corollary A.2.** If `RowOrbit (Dof E) X Y`, then there are `ks` and `σ` such that `B₁ := gmutateSeq (ks.map kp) (M6 E X)`
satisfies `Shape E B₁ σ Y` and `B₁(mk s₁, mk s₂) = 0` for all `s₁, s₂`.
*Proof.* This is the induction of `reach5_of_rowOrbit` (one pair move per letter, `shape_pairMove`), carrying
the extra invariant. It holds at the start because `M6 (mk)(mk) = 0` (`M6_fr_fr`), and it is preserved by A.1
(skewness by `GIsSkew.gmutateSeq`). ∎

**Lemma A.3 (restricted clearing).** Let `B` be skew with every gadget `ends p` pristine (`GadPristine`) and
every frozen–frozen entry divisible by 8. Assume every nonzero frozen–frozen entry `(f,g)` has `(f,g)` or
`(g,f)` in `range ends`. Then a word `W` in slim gadget vertices gives `gmutateSeq W B = zeroFF B`.
*Proof.* Strong induction on `ffMass B`, as in the committed `ff_correct`. Pick `B(f,g) ≠ 0`. If `(f,g) = ends p`,
apply `gadWord f g` (adds 8 to `b_fg`) when `b_fg < 0`, or its reverse (subtracts 8) when `b_fg > 0`. If
`(g,f) = ends p`, do the same to `b_gf = −b_fg`. Either way exactly the entries `(f,g)` and `(g,f)` move by 8 toward 0
(`gmutateSeq_gadWord(_rev)`), so `ffMass` drops (`ffMass_add_sh_lt`). Skewness, pristineness, divisibility by 8 and
the coverage hypothesis are preserved, since only two covered entries changed. ∎

**Proof of Theorem A, (⟸).** Take `ks, σ, B₁` from A.2. Work in the **full** `M6` (a proof-only object, so all
committed lemmas apply). All gadgets of `B₁` are pristine (`GadPristine.gmutateSeq_kp`). All frozen–frozen
entries are `≡ 0 mod 16` (`ff_mod16`). Marker–marker entries are 0, so every nonzero frozen–frozen entry is
marker–data or data–data, and those are covered. A.3 gives `W` over slim gadgets. The final computation of
`mutEquivFix_of_reach5`, verbatim, gives
`gmutateSeq (ks.map kp ++ W.map gd) (M6 X) = grelabel (((σ.sumCongr 1).sumCongr 1)) (M6 Y)`.
Every letter lies in `range embS`, and the relabelling preserves `range embS` and commutes with `embS`
(main by `σ`, everything else fixed). Restrict both sides to `range embS`. By T7 (`gmutateSeq_submatrix`),
the left side becomes `gmutateSeq ks' (M6S X)` and the right side becomes `grelabel (…) (M6S Y)`. ∎

**Lemma A.4 (lifting).** If `(ks, π)` witnesses `MutEquivFixS (M6S X) (M6S Y)`, then
`(ks.map eAct, π.viaFintypeEmbedding eAct)` witnesses `MutEquivFix (M6 X) (M6 Y)`. Here `eAct : ActS ↪ Act` is the
restriction of `embS`.
*Proof.* Let `O = I6 \ range embS`. These are the gadget vertices of non-slim pairs (marker–marker, diagonal, wrong
orientation). In `M6 X` every `o ∈ O` has zero entries with all active vertices of `range embS`: `kp`–`gd` entries are 0,
and so are entries between distinct gadgets (`bd_M6`). By locality (`gmutateSeq_local` with `S = range embS`), the
word changes no entry that has an index in `O`. On `range embS × range embS` the result is
`gmutateSeq ks (M6S X) = grelabel (π ⊕ 1) (M6S Y)` (T7), which is the same block of `grelabel (π' ⊕ 1) (M6 Y)`.
For an entry with an index `o ∈ O`, the left side is `M6 X (x,y)` and the right side is `M6 Y (π'' x, π'' y)`, where
`π''` fixes `O` and `Fr`. Check the cases: `o`–`o'` is the gadget block, independent of `d`; `o`–frozen `f` is
`−gadRow f o`, also independent of `d`; `o`–active in range is 0 on both sides (`bd_M6`; `π''` keeps the range). ∎

**Proof of Theorem A, (⟹).** By A.4, then the committed `reach5_of_mutEquivFix` (Q4, (⟹)) and
`rowOrbit_of_reach5` (Q3). ∎

**Q6 (row gcds) survives.** `M7S := attach (scale lam (M6S E d)) (Gw p)`. The committed argument needs only
the following, where `Gw p f = 4p_f²`:
1. every old active row has a nonzero active entry of absolute value `≤ K*`. Main rows: `|E a.1 t| ≤ Kstar`.
   Slim gadget rows: `gadP i (i+1) = 2 ≤ Kstar`;
2. every frozen row is even and has an active entry `±2`. By (touch), `f` is an end of some `p`. If `f` is the first end,
   use `gadQf 0 = 2`; if it is the second end, use `gadQg 1 = 2`. So the scaled row gcd is exactly `4p_f`;
3. triangle rows have gcd `4p_f²`. This is the generic triangle structure, unchanged.

With `PHyp` unchanged (`p` injective, `p_f > K*`, `p_f ≠ p_g²`), row gcds force the endpoint relabelling to map old
indices to old indices and to fix every frozen index. Then `unfreeze_forward/backward` (generic in `α, β`) and scaling
(`gmutateSeq_scale`) finish. The (⟹) argument of Q4, that the main component cannot land in a 4-vertex gadget, is
reused through A.4, so it needs nothing new. ∎

**Numerical evidence.** `markers.py`: marker–marker entries never become nonzero. `lean/scratch-S/check_A.py` is end to end:
it builds `M6S` with slim gadgets, runs random pair-move words, clears the frozen–frozen block with slim gadget words
(actual mutations), and compares with `M6S(E, Y)` relabelled by `σ`. Result: **120/120 instances restored exactly**,
0 nonzero marker–marker entries, all frozen–frozen entries divisible by 16.

### 2.3 Lean design

New files (no committed file changes): `Tang/SlimMarker.lean`, `Tang/Q6Gen.lean`, `Tang/SlimGadget.lean`,
`Tang/SlimLift.lean`, `Tang/InstanceS.lean`.

**`Tang/SlimMarker.lean` (S-A1).** The proof below compiles as written (`lean/scratch-S/Probe3.lean`):

```lean
theorem mm_pairMove {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    {B : Matrix (I6 K R) (I6 K R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ}
    (hB : GIsSkew B) (h : Shape E B σ d) (s s₁ s₂ : K) :
    gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false))) B) (mk s₁) (mk s₂) =
      B (mk s₁) (mk s₂)
-- proof: gmutate_pair_off + h.mark + skewness; case split s = s₁, s = s₂ (25 lines)

theorem reach5MM_of_rowOrbit {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) {X Y : R → K → ℤ}
    (h : RowOrbit (Dof E) X Y) :
    ∃ (ks : List (Kp K)) (σ : Equiv.Perm (Kp K)),
      Shape E (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) σ Y ∧
      ∀ s s', gmutateSeq (ks.map (kp (R := R))) (M6 E X) (mk s) (mk s') = 0
-- proof: copy of reach5_of_rowOrbit's List.reverseRecOn induction with the extra conjunct
```

**`Tang/Q6Gen.lean` (S-A2): generic Q6.** `M7` is an instance by `rfl`-level unfolding (compiled,
`Probe4.lean`), so this file serves the committed construction and the slim one.

```lean
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
def lamG (p : β → ℕ) : α ⊕ β → ℤ := fun x => match x with | .inl _ => 1 | .inr f => 2 * (p f : ℤ)
def M7G (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (p : β → ℕ) :
    Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ :=
  attach (scale (lamG p) B) (fun f => 4 * (p f : ℤ) ^ 2)
def MutEquivFixG (B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ) : Prop :=
  ∃ (ks : List α) (π : Equiv.Perm α), gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'
structure RowHyp (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (Kst : ℕ) : Prop where
  skew : GIsSkew B
  even : ∀ x y, Even (B x y)
  act : ∀ x, ∃ y, B (.inl x) (.inl y) ≠ 0 ∧ |B (.inl x) (.inl y)| ≤ Kst
  fr : ∀ f, ∃ y, |B (.inr f) (.inl y)| = 2
lemma rowGcd_M7G_act (hB : RowHyp B Kst) (x : α) :
    0 < rowGcd (M7G B p) (.inl (.inl x)) ∧ rowGcd (M7G B p) (.inl (.inl x)) ≤ Kst
lemma rowGcd_M7G_frozen (hB : RowHyp B Kst) (f : β) : rowGcd (M7G B p) (.inl (.inr f)) = 4 * p f
lemma rowGcd_M7G_tri (t : Tri β) : rowGcd (M7G B p) (.inr t) = 4 * (p t.1 : ℤ) ^ 2
theorem mutEquivFixG_scale_iff (hp : ∀ f, 0 < p f) (B B') :
    MutEquivFixG (scale (lamG p) B) (scale (lamG p) B') ↔ MutEquivFixG B B'
theorem gMutEquiv_M7G_iff {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}
    (hB : RowHyp B Kst) (hB' : RowHyp B' Kst) (hK : 2 ≤ Kst)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hsq : ∀ f g, p f ≠ p g ^ 2) :
    GMutEquiv (M7G B p) (M7G B' p) ↔ MutEquivFixG B B'
theorem M7_eq_M7G {K R} [...] (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d : R → K → ℤ) :
    M7 E p d = M7G (M6 E d) p          -- compiled: unfold M7 M7G M6s Gw; congr 1; ext; cases; rfl
theorem mutEquivFix_iff_G (B B' : Matrix (I6 K R) (I6 K R) ℤ) :
    MutEquivFix B B' ↔ MutEquivFixG B B'   -- compiled: unfold; rfl
```
The proofs adapt `QuiverReduction.lean` lines 140–360, replacing every `M6` entry computation by a `RowHyp` field.
Note `RowHyp` needs no frozen–frozen hypothesis: `2p_f · 2p_g · B(f,g)` is divisible by `4p_f` anyway.

**`Tang/SlimGadget.lean` (S-A3): types, restricted clearing, (⟸).** Types and embedding compile (`Probe3.lean`):

```lean
abbrev GadS (P : Type*) := P × Fin 4
abbrev ActS (K P : Type*) := Kp K ⊕ GadS P
abbrev I6S (K R P : Type*) := ActS K P ⊕ Fr K R
structure SlimData (K R P : Type*) where
  ends : P → Fr K R × Fr K R
  inj : Function.Injective ends
  ne : ∀ p, (ends p).1 ≠ (ends p).2
  cover : ∀ f g : Fr K R, f ≠ g → ¬ (f.isLeft ∧ g.isLeft) → ∃ p, ends p = (f, g) ∨ ends p = (g, f)
  touch : ∀ f, ∃ p, (ends p).1 = f ∨ (ends p).2 = f
def embS (S : SlimData K R P) : I6S K R P ↪ I6 K R       -- kp ↦ kp, (p,i) ↦ gd (ends p, i), fr ↦ fr
def eAct (S : SlimData K R P) : ActS K P ↪ Act K R
def M6S (S : SlimData K R P) (E : Matrix K K ℤ) (d : R → K → ℤ) : Matrix (I6S K R P) (I6S K R P) ℤ :=
  (M6 E d).submatrix (embS S) (embS S)
theorem ff_correct_slim [Fintype K] [Fintype R] (S : SlimData K R P) {B : Matrix (I6 K R) (I6 K R) ℤ}
    (hB : GIsSkew B) (hpr : ∀ p, GadPristine B (S.ends p)) (h8 : ∀ f g, 8 ∣ B (.inr f) (.inr g))
    (hcov : ∀ f g, B (.inr f) (.inr g) ≠ 0 → ∃ p, S.ends p = (f, g) ∨ S.ends p = (g, f)) :
    ∃ W : List (P × Fin 4), gmutateSeq (W.map fun w => gd (S.ends w.1, w.2)) B = zeroFF B
theorem mutEquivFixS_of_rowOrbit [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) {E : Matrix K K ℤ} (hE : EHyp E) {X Y : R → K → ℤ}
    (h : RowOrbit (Dof E) X Y) : MutEquivFixG (M6S S E X) (M6S S E Y)
```

**`Tang/SlimLift.lean` (S-A4): (⟹), the iff, Q6 instance.**

```lean
theorem mutEquivFix_of_mutEquivFixS [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) (E : Matrix K K ℤ) (X Y : R → K → ℤ)
    (h : MutEquivFixG (M6S S E X) (M6S S E Y)) : MutEquivFix (M6 E X) (M6 E Y)
theorem mutEquivFixS_iff_rowOrbit (S) {E} (hE : EHyp E) (X Y) :
    MutEquivFixG (M6S S E X) (M6S S E Y) ↔ RowOrbit (Dof E) X Y
theorem rowHyp_M6S (S) {E} (hE : EHyp E) (d) : RowHyp (M6S S E d) (Kstar E)
abbrev I7S (K R P : Type*) := I6S K R P ⊕ Tri (Fr K R)
def M7S (S) (E) (p : Fr K R → ℕ) (d) : Matrix (I7S K R P) (I7S K R P) ℤ := M7G (M6S S E d) p
theorem rowOrbit_iff_mutEquivS (S) {E} {p} (hE : EHyp E) (hp : PHyp E p) {N : ℕ}
    (e : I7S K R P ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7S S E p X)) (reindex e e (M7S S E p Y))
```
`mutEquivFix_of_mutEquivFixS` uses `Equiv.Perm.viaFintypeEmbedding` (`_apply_image`, `_apply_notMem_range`, both in
Mathlib), `gmutateSeq_local`, `gmutateSeq_submatrix`, `bd_M6`, `M6_gd_row/col`, `gadEntry`.

**`Tang/InstanceS.lean` (S-A5).** Everything is generic in `m` first, so the exporter can reuse it by `rfl`. This is
the lesson of `Export.lean`, which had to re-define `eTg`.

```lean
abbrev PG (m : ℕ) := ((Fin m × Bool) × V4) ⊕ Fin 6
def dPair : Fin 6 → V4 × V4 := ![((0,0),(0,1)), ((0,0),(1,0)), ((0,0),(1,1)),
                                 ((0,1),(1,0)), ((0,1),(1,1)), ((1,0),(1,1))]
def slimG (m : ℕ) (hm : 0 < m) : SlimData (Fin m × Bool) V4 (PG m)
  -- ends (inl (s, c)) = (inl s, inr c); ends (inr j) = (inr (dPair j).1, inr (dPair j).2)
def NTSof (m : ℕ) : ℕ :=
  ((m * 2 * 2 + (m * 2 * 4 + 6) * 4) + (m * 2 + 2 * 2)) + (m * 2 + 2 * 2) * (2 * 3)
theorem NTSof_eq (m : ℕ) : NTSof m = 50 * m + 52
def eTSg (m : ℕ) : I7S (Fin m × Bool) V4 (PG m) ≃ Fin (NTSof m)   -- finSumFinEquiv/finProdFinEquiv only
variable {k : ℕ} (rels : List (WordProblem.Word k))
def slimT : SlimData (KT rels) V4 (PG (mT rels)) := slimG (mT rels) (by have := mT_ge rels; omega)
def NTS : ℕ := NTSof (mT rels)
def quiverOfS (d : V4 → KT rels → ℤ) : Mat (NTS rels) :=
  Matrix.reindex (eTSg (mT rels)) (eTSg (mT rels)) (M7S (slimT rels) (ET rels) (pT rels) d)
theorem quiverOfS_skew (d) : IsSkew (quiverOfS rels d)
theorem isTrivial_iff_mutEquivS (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔ MutEquiv (quiverOfS rels (XT rels)) (quiverOfS rels (YT rels u))
-- proof: the 6 lines of isTrivial_iff_mutEquiv with rowOrbit_iff_mutEquivS (slimT rels) in place of
-- rowOrbit_iff_mutEquiv; ehyp_Emat, phyp_pT, frame_iff, Dmat_eq_Dof, isTrivial_iff_refl unchanged.
```

### 2.4 Reuse map

Used **verbatim** (committed): `shape_pairMove`, `rowOrbit_of_reach5`, `reach5_of_mutEquivFix`, `ff_mod16`,
`GadPristine.gmutateSeq_kp`, `gadPristine_M6`, `gmutateSeq_gadWord(_rev)`, `ffMass_add_sh_lt`, `zeroFF_*`,
`GIsSkew.add_sh`, `GadPristine.add_sh`, `gmutateSeq_local`, `gmutateSeq_submatrix`, `bd_M6`, `M6_gd_row/col`,
`unfreeze_forward/backward`, `attach_*`, `gmutateSeq_scale`, `grelabel_scale`, `scale_injective`, `rowGcd_*` (T10),
`Kstar_ge`, `two_le_Kstar`, the whole of Q7–Q9 (`frame_iff`, `isTrivial_iff_refl`, …), `ET`, `XT`, `YT`, `pT`,
`phyp_pT`, `eKT`, `eFrT`, `eKpT`, `eTriT`.
**Generalized in new files** (copied with a changed hypothesis, originals untouched): `reach5_of_rowOrbit` →
`reach5MM_of_rowOrbit` (+invariant); `ff_correct` → `ff_correct_slim` (coverage instead of "all pairs");
`mutEquivFix_of_reach5` (final `ext`) → inside `mutEquivFixS_of_rowOrbit`; `rowGcd_M7_*`, `mutEquivFix_scale_iff`,
`gMutEquiv_M7_iff` → `Q6Gen` (abstract `RowHyp`); `Instance.lean` numbering → `eTSg`.

### 2.5 Size

`N_A = |Kp| + 4|P| + |Fr| + |Tri| = 4mT + 4(8mT+6) + (2mT+4) + 6(2mT+4) = 50 mT + 52`.
With ordered pairs (fallback, if the orientation case split in `ff_correct_slim` turns out awkward) it is
`82 mT + 76`. After (A) the triangles (`12 mT`) and markers (`2 mT`) are a visible share (see §8).

---

## 3. Reduction (B): fewer generators

### 3.1 Options compared

| route | idea | generators / relators | mT | Lean cost | verdict |
|---|---|---|---|---|---|
| **B1** HNN 2-generator embedding (Higman–Neumann–Neumann 1949; Lyndon–Schupp IV, Thm 3.1) | `G ↪ ⟨a, t⟩`, every relator rewritten | 2 / `r` | `8(1+r) = 32q + 24` | ≈ 330 lines; freeness via the committed `BaseGroup.G` (probed); Mathlib `HNNExtension.of_injective` | **chosen** |
| B2 Aanderaa–Cohen with shared stable letters | one stable letter per class of quadruples with equal direction and distinct `c`; the `x`/`y` relators are shared per letter | `L + 4` / `q + 3L + 2` | `(2L+12)(q+3L+3)`; with B1 on top `8(q + 3L + 3)` | new Britton/"good subgroup" theory for amalgamated domains `F(I × ℤ²) ⋊ ℤ²`, new presentation file, `c`-multiplicity bookkeeping: ≥ 1,000 lines | later (§8): a further ≈ 4× on top of B1 |
| B3 change Tang's `𝒯` | drop `allGens × relators` | — | — | the products are exactly what makes each relator central in `E`, which `isTrivial_iff_mem_N` uses (⟹). A replacement needs a new membership theorem (Q9 is 685 lines) and still needs ≥ one relation per (generator of `E`, relator) for centrality, so it is no better than B1 once `k = 2` | rejected |
| B4 drop Tang's two paddings | use `t₀, s₀` for the frame spanning instead of `pad 0/1` | — | `6(1+r)` instead of `8(1+r)` | parallel copy of `PingPong`/`Words`/`Membership`/`Instance` with a new `Gen`: ≈ 1,500 lines for 25% | rejected |

B1 really reduces `mT` from `(2q+12)(4q+3) ≈ 2k·r` to `8(1+r) = O(r)`.

### 3.2 Paper proof of B1

Let `G = ⟨a₁,…,a_k | R₁,…,R_r⟩` and `Q = G ∗ F(a,b)`.

**Lemma B.1.** In `F(a,b)` the elements `b^{-i} a b^{i}` (`0 ≤ i ≤ k`) are a free basis of the subgroup `A` they generate.
*Proof.* Let `ρ : F(a,b) → WordProblem.G = F(ℤ²) ⋊ ℤ²` send `a ↦ t(0,0)` and `b ↦ x`. By `tt_eq`,
`ρ(b^{-i}ab^{i}) = x^{-i} t(0,0) x^{i} = t(i,0)`. So `ρ` composed with `F_{k+1} → A` is `inl ∘ FreeGroup.map (i ↦ (i,0))`, which
is injective (`FreeGroup.map_injective`, `SemidirectProduct.inl_injective`). Hence `F_{k+1} → A` is injective. ∎

**Lemma B.2.** In `Q`, with `g₀ = 1` and `g_i = a_i` (`1 ≤ i ≤ k`), the elements `g_i a^{-i} b a^{i}` (`0 ≤ i ≤ k`, so
`b` for `i = 0`) are a free basis of the subgroup `B` they generate.
*Proof.* Compose with `snd : Q → F(a,b)` (kills `G`) and `ρ' : a ↦ x, b ↦ t(0,0)`. The images are again `t(i,0)`. ∎

Let `φ : A ≃ B` send the basis to the basis (`MonoidHom.ofInjective`) and let `K = HNN(Q, A, B, φ)` (Mathlib
convention `t · a · t⁻¹ = φ(a)`). Then `of : Q → K` is injective (Britton, Mathlib `HNNExtension.of_injective`) and
`inl : G → Q` is injective (`Monoid.Coprod.inl_injective`). In `K`, `t a t⁻¹ = b` and `t b^{-i} a b^{i} t⁻¹ = a_i a^{-i} b a^{i}`.
So `a_i = w_i(a,t)` with

    w_i = t² a^{-i} t⁻¹ a t a^{i} t⁻² a^{-i} t a⁻¹ t⁻¹ a^{i},   |w_i| = 4i + 10

(free reduction checked by `lean/scratch-S/check_B.py`). Generator `j : Fin k` of `G` uses `i = j + 1`.

**Theorem B.** `IsTrivial (twoGenRels rels) (twoGenWord u) ↔ IsTrivial rels u`, where `twoGenWord` substitutes
`(j, true) ↦ w_{j+1}`, `(j, false) ↦ w_{j+1}⁻¹` and `twoGenRels rels = rels.map twoGenWord`.
*Proof.* (⟸) The substitution induces a hom `PresentedGroup rels → PresentedGroup (twoGenRels rels)`; relators go to
relators. (⟹) `ψ : PresentedGroup (twoGenRels rels) → K`, `a ↦ of (inr a)`, `t ↦ t`, is well defined because
`ψ(R_j(w)) = R_j(a_i) = 1`. Then `ψ(twoGenWord u) = of (inl [u])`, so triviality gives `[u] = 1` by the two
injectivities. ∎ (Tietze: `K` *is* `⟨a, t | twoGenRels⟩`, but only the hom `ψ` is needed.)

### 3.3 Lean design: `WordProblem/TwoGen.lean` (S-B1)

Freeness, compiled as written (`lean/scratch-S/Probe2.lean`, ≈ 45 lines). It imports only
`QuiverMutation.WordProblem.BaseGroup`:

```lean
def aW (i : ℕ) : FreeGroup (Fin 2) := (FreeGroup.of 1)^(-(i:ℤ)) * FreeGroup.of 0 * (FreeGroup.of 1)^(i:ℤ)
def fA (k : ℕ) : FreeGroup (Fin (k+1)) →* FreeGroup (Fin 2) := FreeGroup.lift fun i => aW i.val
theorem fA_inj (k : ℕ) : Function.Injective (fA k)       -- via ρ = FreeGroup.lift ![T0, X], ρ (aW i) = tt i 0
def bW (g : ℕ → P) (i : ℕ) : Monoid.Coprod P (FreeGroup (Fin 2)) :=
  Monoid.Coprod.inl (g i) * Monoid.Coprod.inr ((FreeGroup.of 0)^(-(i:ℤ)) * FreeGroup.of 1 * (FreeGroup.of 0)^(i:ℤ))
def fB (g : ℕ → P) (k : ℕ) : FreeGroup (Fin (k+1)) →* Monoid.Coprod P (FreeGroup (Fin 2)) :=
  FreeGroup.lift fun i => bW g i.val
theorem fB_inj (g : ℕ → P) (k : ℕ) : Function.Injective (fB g k)   -- via ρ' ∘ Monoid.Coprod.snd
```
(The probe has an unused `g 0 = 1` argument in `fB`. Drop it there; it is needed only for the HNN identity at `i = 0`.)

Remaining statements:
```lean
def wW (i : ℕ) : Word 2      -- the word above; a = 0, t = 1
theorem wW_length (i : ℕ) : (wW i).length = 4 * i + 10
def twoGenWord {k : ℕ} (u : Word k) : Word 2 :=
  u.flatMap fun p => if p.2 then wW (p.1.val + 1) else invWord (wW (p.1.val + 1))
def twoGenRels {k : ℕ} (rels : List (Word k)) : List (Word 2) := rels.map twoGenWord
theorem twoGenRels_length {k : ℕ} (rels : List (Word k)) : (twoGenRels rels).length = rels.length
-- internal: P := PresentedGroup (relSet rels); gG (j+1) = PresentedGroup.of j, gG 0 = 1;
--   A := ((Monoid.Coprod.inr).comp (fA k)).range, Bs := (fB gG k).range,
--   φ := (MonoidHom.ofInjective hA).symm.trans (MonoidHom.ofInjective hB), KH := HNNExtension _ A Bs φ
theorem evalW_wW (j : Fin k) : evalW ![HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)), HNNExtension.t]
    (wW (j.val + 1)) = (HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.of j)) : KH)
theorem isTrivial_twoGen_iff {k : ℕ} (rels : List (Word k)) (u : Word k) :
    IsTrivial (twoGenRels rels) (twoGenWord u) ↔ IsTrivial rels u
```
`evalW_wW` comes from `HNNExtension.t_mul_of` at `⟨inr (aW 0), _⟩` and `⟨inr (aW i), _⟩`, rewritten with
`MonoidHom.ofInjective_apply`; then the `group` tactic.

### 3.4 Size and word lengths

`mT(twoGenRels rels) = (4 + 2·2)(1 + r) = 8(1 + r)` (committed `mT_eq` at `k = 2` plus `twoGenRels_length`). With
`r = 4q + 2`: `mT = 32q + 24`.

Entry bit-lengths grow with the longest normal word, which is about twice the longest relator. Today the longest relator is
`≈ 2M²` (`tgtT = t(c,0)`, `c < M²`). After B1 it is `≤ 44 M²`, since `x ↦` 18 letters and `y ↦` 22. With (C), `M` drops from
`nS + 6Q + 3` to `nS + Q + 3`. K215: today `2·1301² ≈ 3.4·10⁶`, with (B)+(C) `44·221² ≈ 2.1·10⁶`. So the bit size of
the entries does not grow. The number of nonzero entries is dominated by the dense main block, `≈ 8 mT²` above the
diagonal (K215, all three reductions: `≈ 1.4·10¹⁰`; Antihydra: `≈ 1.5·10⁷`).

---

## 4. Reduction (C): standard Turing machines directly

### 4.1 Semantics: `WordProblem/StdTM.lean` (S-C1)

```lean
structure StdTM where
  nQ : ℕ
  nS : ℕ
  δ : ℕ → ℕ → Option (ℕ × Turing.Dir × ℕ)      -- (q, s) ↦ (write w, move D, next state q'); none = halt
  nQ_pos : 0 < nQ
  nS_pos : 0 < nS
  δ_bound : ∀ q s w D q', δ q s = some (w, D, q') → w < nS ∧ q' < nQ
def StdTM.step (T : StdTM) (c : Turing.TM0.Cfg ℕ ℕ) : Option (Turing.TM0.Cfg ℕ ℕ) :=
  (T.δ c.q c.Tape.head).map fun e => ⟨e.2.2, (c.Tape.write e.1).move e.2.1⟩
def StdTM.Halts (T : StdTM) (l : List ℕ) : Prop :=
  (StateTransition.eval T.step (Turing.TM0.init l)).Dom
def stdOK (Q nS : ℕ) (std : List Exec.StdEntry) : Bool     -- every entry within bounds
def StdTM.ofList (Q nS : ℕ) (std : List Exec.StdEntry) (hQ : 0 < Q) (hS : 0 < nS)
    (h : stdOK Q nS std = true) : StdTM     -- δ q s = if q < Q ∧ s < nS then std.getD (nS*q+s) none else none
```
This reuses `Exec.StdEntry`/`Exec.parseStd`, the bbchallenge format of `PerProgram.lean`. It is the semantics of the
external ZFC theorems for K211/K215 and of bbchallenge, so it **removes the informal `stdToTM0` correspondence** that
`ZFMachine.lean`'s docstring notes "is not a Lean theorem". Optional S-C3 proves that correspondence anyway, so the
committed `zf_halts_iff` statements can be related to the new ones.

### 4.2 The compiler and its correctness

`MS = nS + Q + 3`. Digits: `0` virgin, `s + 1` symbol `s`, `stD q = nS + 1 + q`, `glD = nS + 1 + Q`, `erD = nS + 2 + Q`.
```
stdRule q d := match δ q (d − 1) with
  | none           => ((d−1+1)·MS + glD, L)        -- halt: start the cleanup (as in Simulate)
  | some (w, D, q') => ((w+1)·MS + stD q', D)
δS (stD q, d) = δS (d, stD q) = stdRule q d        (q < Q, d ≤ nS)       -- normal and mirrored form
δS (a, glD), δS (erD, b)                           -- cleanup, verbatim from Simulate.lean
```
Representation, the same `Rep` as `Simulate.lean`: `(⟦L⟧·MS + stD q, ⟦R⟧·MS + d)` (normal) or
`(⟦L⟧·MS + d, ⟦R⟧·MS + stD q)` (mirrored), where `⟦·⟧ = tapeVal` and `d = 0` or `s + 1` is the head digit.

**Lemma C.1 (one step).** One TM step `(q, s) ↦ (w, D, q')` is exactly one modular step, from either form.
* R from normal: `α' = ⟦L⟧MS² + (w+1)MS + stD q' = ⟦w::L⟧MS + stD q'` and `β' = ⟦R⟧ = ⟦R.tail⟧MS + hd R`. That is the
  normal form of `⟨q', (tape.write w).move R⟩`.
* L from normal: `α' = ⟦L⟧ = ⟦L.tail⟧MS + hd L` and `β' = ⟦R⟧MS² + (w+1)MS + stD q' = ⟦w::R⟧MS + stD q'`. That is the
  mirrored form.
* R and L from mirrored: the same two formulas, with the roles of the popped digits swapped.

Halting and the cleanup are identical to `Simulate.lean` (`stateRule_none`, `cleanup_gl`, `cleanup_er`). With
`StateTransition.tr_eval`/`tr_eval_dom` (as in `sim_halts_iff`) we get **Theorem C**:
`((stD 0, tapeValS l)) ∈ (simStd T).Halting ↔ T.Halts l`, with `q = (2Q+2)(nS+1)` quadruples (normal `Q(nS+1)`,
mirrored `Q(nS+1)`, `glD` `nS+1`, `erD` `nS+1`).

Numerical check: `lean/scratch-S/check_C.py` compiles BB(2), BB(3), BB(4) and Antihydra. It checks the representation after
every step: 5, 13, 106 and 3000 TM steps were each simulated by the same number of modular steps; the three halting
machines reach `(0,0)`; quadruple counts are `(2Q+2)(nS+1)` (Antihydra: 42).

### 4.3 Lean design: `WordProblem/SimulateStd.lean` (S-C2)

```lean
namespace StdSim
def MS (T : StdTM) : ℕ := T.nS + T.nQ + 3
def stD (T : StdTM) (q : ℕ) : ℕ := T.nS + 1 + q
def glD (T : StdTM) : ℕ := T.nS + 1 + T.nQ
def erD (T : StdTM) : ℕ := T.nS + 2 + T.nQ
def tapeValS (T : StdTM) (L : List ℕ) : ℕ := L.foldr (fun s acc => s + 1 + MS T * acc) 0
def stdRule (T : StdTM) (q d : ℕ) : Option (ℕ × Turing.Dir)
def δS (T : StdTM) (a b : ℕ) : Option (ℕ × Turing.Dir)
def simStd (T : StdTM) : WordProblem.ModMachine
theorem simStd_quads_length (T : StdTM) : (simStd T).quads.length = (2 * T.nQ + 2) * (T.nS + 1)
theorem simStd_halts_iff (T : StdTM) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    ((↑(stD T 0), ↑(tapeValS T l)) : ℤ × ℤ) ∈ (simStd T).Halting ↔ T.Halts l
```
`simStd_quads_length` copies the `range_M_split`/`countP` argument of `PerProgram.quads_length` with four blocks
instead of five. The digit lemmas (`digit_split`, `step_nat`, `tapeVal_eq`, `hdD`) must be restated for `MS`, because
the committed ones are tied to `UnivTable`'s `M T` (≈ 120 duplicated lines; no committed file changes).

Optional S-C3 (`WordProblem/StdBridge.lean`):
```lean
theorem stdToTM0_halts_iff (Q nS : ℕ) (std : List Exec.StdEntry) (hQ hS h) (l : List ℕ) :
    (StdTM.ofList Q nS std hQ hS h).Halts l ↔
      (Exec.mkTable (3 * Q) nS (Exec.stdToTM0 Q nS std) 0 0 0 _ _ _ _ _ _).Halts l
```
The proof uses `Respects` with "main TM0 configuration = standard configuration": one standard step corresponds to two
TM0 steps, through the intermediate state `Q + 2q' + dirIdx D`.

### 4.4 Remarks
* **Universal instance:** (C) does not apply. `univTable` is a TM0 table from Mathlib's `TM1to0`. Turning it into a
  standard machine adds a state for every write target, so `Q_std ≤ 2 nQ` and `(2Q_std+2)(nS+1)` is *worse* than
  `(3nQ+2)(nS+1)`. The universal rows of §5 therefore use (A), (B) and (A)+(B) only.
* **Halt labels:** `k211Std`/`k215Std` have an explicit halt-label state with no transitions (212/216 states). The
  numbers below use the committed tables as they are. Replacing transitions into the label by `none` (which preserves
  halting) would give K215 `Q = 215`, `q = 1296`, `N = 2,074,852`.
* **Optional pruning (C+):** normal-form rules are needed only for the start state and R-targets, and mirrored rules only
  for L-targets. For Antihydra that is 9 state-forms instead of 12: `q = 33`, `N = 54,052` with (A)+(B). It makes the
  closed form table-dependent, so it is not in the main plan.

---

## 5. Combined: per-program theorems, exporter, sizes

### 5.1 Closed forms

| | quadruples `q` | relators `r` | generators `k` | `mT` | `N` |
|---|---|---|---|---|---|
| now (TM0) | `(3nQ+2)(nS+1)` | `4q+2` | `q+4` | `(2q+12)(4q+3)` | `4mT + 4(2mT+4)² + 7(2mT+4)` |
| (A) | | | | | `50 mT + 52` |
| (B) | | | `2` | `32q + 24` | |
| (C) (std, `Q` states) | `(2Q+2)(nS+1)` | | | | |
| **(A)+(B)** | | | | | **`1600 q + 1252`** |
| **(A)+(B)+(C)** | | | | | **`3200 (Q+1)(nS+1) + 1252`** |

Asymptotically: now `≈ 1024 q⁴`; (A) `≈ 400 q²`; (B) `≈ 16384 q²`; (A)+(B) `= 1600 q`.

### 5.2 Final theorems (S-E1 `Exec/PerProgramS.lean`, S-E2 `Exec/ZFMachineS.lean`, S-A7 `Tang/MainS.lean`)

```lean
namespace Exec
open WordProblem Tang StdSim
/-- (A)+(B) quivers of a finite presentation. -/
def srcQ2 {k : ℕ} (rels : List (Word k)) : Mat (NTS (twoGenRels rels)) := quiverOfS _ (XT _)
def tgtQ2 {k : ℕ} (rels : List (Word k)) (u : Word k) : Mat (NTS (twoGenRels rels)) :=
  quiverOfS _ (YT _ (twoGenWord u))
theorem isTrivial_iff_mutEquiv2 {k : ℕ} (rels : List (Word k)) (u : Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQ2 rels) (tgtQ2 rels u)
  -- (isTrivial_twoGen_iff rels u).symm.trans (isTrivial_iff_mutEquivS _ _)
theorem NTS_twoGen {k : ℕ} (rels : List (Word k)) : NTS (twoGenRels rels) = 400 * rels.length + 452

/-- TM0 tables, (A)+(B) (and (A) alone: `halts_iff_mutEquivS`, `N = 50 mT + 52`). -/
theorem halts_iff_mutEquivAB (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQ2 (presRels (simMachine T)))
      (tgtQ2 (presRels (simMachine T)) (commWord (simMachine T).quads.length (stD T 0) (tapeVal T l)))
theorem NAB_eq (T : UnivTable) :
    NTS (twoGenRels (presRels (simMachine T))) = 1600 * ((3 * T.nQ + 2) * (T.nS + 1)) + 1252

/-- Standard machines, (A)+(B)+(C). -/
def srcQuiverStd (T : StdTM) := srcQ2 (presRels (simStd T))
def tgtQuiverStd (T : StdTM) (l : List ℕ) :=
  tgtQ2 (presRels (simStd T)) (commWord (simStd T).quads.length (stD T 0) (tapeValS T l))
theorem std_halts_iff_mutEquiv (T : StdTM) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverStd T) (tgtQuiverStd T l)
  -- (simStd_halts_iff T l hl).symm.trans ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquiv2 _ _))
theorem NStd_eq (T : StdTM) :
    NTS (twoGenRels (presRels (simStd T))) = 3200 * ((T.nQ + 1) * (T.nS + 1)) + 1252

def antihydraM : StdTM := StdTM.ofList 6 2 antihydraStd (by decide) (by decide) (by decide)
theorem antihydraM_halts_iff :
    antihydraM.Halts [] ↔ MutEquiv (srcQuiverStd antihydraM) (tgtQuiverStd antihydraM [])
theorem antihydraM_N : NTS (twoGenRels (presRels (simStd antihydraM))) = 68452   -- rw [NStd_eq]; rfl
-- with S-C3: theorem antihydra_std_iff : antihydra.Halts [] ↔ antihydraM.Halts []
end Exec
```
S-E2 (new file importing `ZFMachine.lean`, written **after** the ZF agent is done; `ZFMachine.lean` itself is not touched):
`zfStd := StdTM.ofList 212 2 k211Std …`, `zf_halts_iffS : zfStd.Halts [] ↔ MutEquiv (srcQuiverStd zfStd) (tgtQuiverStd zfStd [])`,
`zf_NS = 2,046,052`; `zf215Std := StdTM.ofList 216 2 k215Std …`, `zf215_halts_iffS`, `zf215_NS = 2,084,452`.

S-A7 (`Tang/MainS.lean`, optional): `tangNS := NTS (twoGenRels nbRels)` (`= 2,498,036,833,252`),
`tangQuiverS c n := quiverOfS _ (YT _ (twoGenWord (nbWord c n)))`, `tangQuiverS_spec`, `mutEquivS_undecidable`.
This needs `primrec_quiverOfS_YT` (S-A6, adapting `Tang/Computability.lean`: `M7S` is affine in `d` because `M6` is)
and `Primrec twoGenWord` (`List.flatMap` of a finite table).

**Exporter (S-A5).** `Exec/ExportS.lean` reuses `Q4`, `w4`, `normals`, `Prep`/`prep` (the fields `E, p, d` are the same),
`ET_eq`, `pT_eq`, `dF_eq`, `xq`, `yq`, `rowsOf_xq`, `rowsOf_yq`, `allKT`, `allKp`, `allV4`, `allFr`. It adds:
`candS m` (main `4m+5`; slim gadget `6`; marker `2 + 16 + 2`; data `4m + 8m + 12 + 2`; triangle `4`),
`mem_candS_of_ne` (for all `E p d`), `rowGS`, `dumpGS`, `mem_dumpGS`, `prepS_M7S`, `fastEntryS_eq`, `dumpS`,
`mem_dumpBS`, `mem_dumpXS`. `Exec/Group2QuiverS.lean` is the executable: `group2quiverS PRES [--word …] [--twogen]`
and `--tm "1RB1RA_…"`, which runs the verified chain parseStd → `StdTM.ofList` → `simStd` → `presRels` →
`twoGenRels` → slim dump. The one committed-file change: add `lean_exe group2quiverS where root :=
\`QuiverMutation.Exec.Group2QuiverS` to `lean/lakefile.lean`. That edit is additive and only needed for a compiled binary
(`lake env lean --run` works without it).

### 5.3 Exact sizes (from `lean/scratch-S/sizes.py`; the "now" rows equal the committed `antihydra_sizes`/`zfTable215_N`)

| machine | reductions | `q` | `k` | `r` | `mT` | **`N`** |
|---|---|---|---|---|---|---|
| Antihydra | – | 168 | 172 | 674 | 234,900 | 882,867,421,892 |
| Antihydra | A | 168 | 172 | 674 | 234,900 | 11,745,052 |
| Antihydra | B | 168 | 2 | 674 | 5,400 | 467,002,892 |
| Antihydra | AB | 168 | 2 | 674 | 5,400 | 270,052 |
| Antihydra | C | 42 | 46 | 170 | 16,416 | 4,313,107,100 |
| Antihydra | AC | 42 | 46 | 170 | 16,416 | 820,852 |
| Antihydra | BC | 42 | 2 | 170 | 1,368 | 30,055,052 |
| Antihydra | **ABC** | 42 | 2 | 170 | 1,368 | **68,452** |
| K211 | – | 5,730 | 5,734 | 22,922 | 262,972,656 | 1,106,473,906,422,867,260 |
| K211 | A | 5,730 | 5,734 | 22,922 | 262,972,656 | 13,148,632,852 |
| K211 | B | 5,730 | 2 | 22,922 | 183,384 | 538,090,100,876 |
| K211 | AB | 5,730 | 2 | 22,922 | 183,384 | 9,169,252 |
| K211 | C | 1,278 | 1,282 | 5,114 | 13,135,320 | 2,760,587,181,134,732 |
| K211 | AC | 1,278 | 1,282 | 5,114 | 13,135,320 | 656,766,052 |
| K211 | BC | 1,278 | 2 | 5,114 | 40,920 | 26,794,497,932 |
| K211 | **ABC** | 1,278 | 2 | 5,114 | 40,920 | **2,046,052** |
| K215 | – | 5,838 | 5,842 | 23,354 | 272,973,240 | 1,192,230,258,481,367,372 |
| K215 | A | 5,838 | 5,842 | 23,354 | 272,973,240 | 13,648,662,052 |
| K215 | B | 5,838 | 2 | 23,354 | 186,840 | 558,562,290,572 |
| K215 | AB | 5,838 | 2 | 23,354 | 186,840 | 9,342,052 |
| K215 | C | 1,302 | 1,306 | 5,210 | 13,631,976 | 2,973,293,432,455,340 |
| K215 | AC | 1,302 | 1,306 | 5,210 | 13,631,976 | 681,598,852 |
| K215 | BC | 1,302 | 2 | 5,210 | 41,688 | 27,809,648,012 |
| K215 | **ABC** | 1,302 | 2 | 5,210 | 41,688 | **2,084,452** |
| universal | – | 1,561,273,020 | 1,561,273,024 | 6,245,092,082 | 1.95·10¹⁹ (19,500,587,628,148,106,316) | 6.08·10³⁹ (6,084,366,685,489,327,789,932,783,423,537,570,187,700) |
| universal | A | 1,561,273,020 | 1,561,273,024 | 6,245,092,082 | 19,500,587,628,148,106,316 | 975,029,381,407,405,315,852 |
| universal | B | 1,561,273,020 | 2 | 6,245,092,082 | 49,960,736,664 | 39,937,203,332,249,641,988,876 |
| universal | **AB** | 1,561,273,020 | 2 | 6,245,092,082 | 49,960,736,664 | **2,498,036,833,252** |

K215 with the halt label dropped (`Q = 215`): C 2,919,003,415,965,092; AC 675,347,452; BC 27,554,091,020;
ABC 2,074,852. Antihydra with (C+) pruning: ABC 54,052.

---

## 6. Milestones

Each milestone is one Lean agent; its final theorems use only standard axioms (axiom check in its own
`lean/scratch-S<id>/Axioms.lean`). Line counts are estimates of new code.

| id | file(s) (all new) | deliverable (main statements) | lines | depends on |
|---|---|---|---|---|
| **S-A1** | `Tang/SlimMarker.lean` | `mm_pairMove` (proof in `scratch-S/Probe3.lean`), `reach5MM_of_rowOrbit` | 90 | committed Q2 |
| **S-A2** | `Tang/Q6Gen.lean` | `lamG`, `M7G`, `MutEquivFixG`, `RowHyp`, `rowGcd_M7G_*`, `mutEquivFixG_scale_iff`, `gMutEquiv_M7G_iff`, `M7_eq_M7G`, `mutEquivFix_iff_G` | 230 | committed Q5, Q6 |
| **S-A3** | `Tang/SlimGadget.lean` | `SlimData`, `embS`, `eAct`, `M6S`, `ff_correct_slim`, `mutEquivFixS_of_rowOrbit` | 240 | S-A1, S-A2 (for `MutEquivFixG`) |
| **S-A4** | `Tang/SlimLift.lean` | `mutEquivFix_of_mutEquivFixS`, `mutEquivFixS_iff_rowOrbit`, `rowHyp_M6S`, `I7S`, `M7S`, `rowOrbit_iff_mutEquivS` | 220 | S-A3, S-A2 |
| **S-A5** | `Tang/InstanceS.lean` | `PG`, `dPair`, `slimG`, `NTSof(_eq)`, `eTSg`, `slimT`, `NTS`, `quiverOfS`, `quiverOfS_skew`, `isTrivial_iff_mutEquivS` | 200 | S-A4, committed Q7–Q11 |
| S-A6 | `Exec/ExportS.lean`, `Exec/Group2QuiverS.lean` (+1 lakefile line) | slim exporter and binary (§5.2) | 300 + 100 | S-A5 (S-B1, S-C2 for `--twogen`/`--tm`) |
| S-A7 | `Tang/ComputabilityS.lean`, `Tang/MainS.lean` | `primrec_quiverOfS_YT`; universal slim+2-gen statements | 120 + 90 | S-A5, S-B1 |
| **S-B1** | `WordProblem/TwoGen.lean` | `aW`, `fA_inj`, `bW`, `fB_inj` (probed), `wW`, `twoGenWord`, `twoGenRels(_length)`, `evalW_wW`, `isTrivial_twoGen_iff` | 330 | committed `BaseGroup`, `Defs` |
| **S-C1** | `WordProblem/StdTM.lean` | `StdTM`, `step`, `Halts`, `stdOK`, `ofList` | 100 | committed `PerProgram` (`StdEntry`) |
| **S-C2** | `WordProblem/SimulateStd.lean` | `simStd`, `simStd_quads_length`, `simStd_halts_iff` | 450 | S-C1, committed `ModMachine` |
| S-C3 | `WordProblem/StdBridge.lean` | `stdToTM0_halts_iff` (optional) | 160 | S-C1 |
| **S-E1** | `Exec/PerProgramS.lean` | §5.2: `isTrivial_iff_mutEquiv2`, `NTS_twoGen`, `halts_iff_mutEquivS`/`AB`, `NAB_eq`, `std_halts_iff_mutEquiv`, `NStd_eq`, `antihydraM`, `antihydraM_halts_iff`, `antihydraM_N = 68452` | 260 | S-A5, S-B1, S-C2 |
| S-E2 | `Exec/ZFMachineS.lean` | K211/K215 statements, `N = 2,046,052 / 2,084,452` | 70 | S-E1, `ZFMachine.lean` finished |

Total ≈ 2,960 lines (core, bold: ≈ 2,120). Schedule with ≤ 2 agents at a time: {S-A1, S-B1} → {S-A2, S-C1} →
{S-A3, S-C2} → {S-A4, S-C3 or S-A6-prep} → {S-A5} → {S-E1, S-A6} → {S-A7, S-E2}.

Prompt notes for the agents. S-A3/S-A4 should state `embS` simp lemmas first (`embS_kp`, `embS_gd`, `embS_fr`,
`range` characterisation) and then do the case analysis of A.4 with `rcases x with ((a | ⟨p,i⟩) | f)`. S-A2 should copy
the committed proof skeleton of `gMutEquiv_M7_iff` and replace entry computations by `RowHyp` fields. S-B1 starts from
`scratch-S/Probe2.lean`. S-E1 must qualify the digit names, because `WordProblem.stD` (TM0, `Simulate.lean`) and
`StdSim.stD` (standard) clash under `open`.

---

## 7. Risks

1. **A.4 lifting (S-A4):** case explosion on nested sums `(Kp ⊕ Gad) ⊕ Fr` against `(Kp ⊕ GadS) ⊕ Fr`.
   Mitigation: prove "entries with an index outside `range embS` are unchanged and `d`-independent" as two separate lemmas.
   `viaFintypeEmbedding` needs `Fintype (ActS K P)` and `DecidableEq (Act K R)` (both available).
2. **Orientation in `ff_correct_slim`:** if it gets awkward, take ordered marker–data pairs (fallback
   `N = 82 mT + 76`; data–data ordered pairs are 12, negligible).
3. **Slim exporter completeness `mem_candS_of_ne`:** the committed `mem_cand_of_ne` is a brittle `simp_all`/`first` script.
   The slim one adds `ends`-dependent cases. Mitigation: state candidates through `embS` (`M7S x y = M7 (embS x) (embS y)` on
   the `I6S` block) and reuse the committed `mem_cand_of_ne` there.
4. **`evalW_wW` (S-B1):** coercions through `MonoidHom.ofInjective` and `HNNExtension.t_mul_of` on subtype elements.
   This is a small computation, but `group` may need help with `zpow` of `t`. Fallback: prove the two HNN identities as
   lemmas and finish with `simp [mul_assoc]` plus `group`.
5. **Instance search / heartbeats:** the committed `I6` needed a manual `DecidableEq` instance (`instDecidableEqI6`).
   `I6S`/`I7S` will too.
6. **`simStd_quads_length` (S-C2):** `omega`-heavy digit case splits as in `PerProgram`. Low risk (a template exists).
7. **No mathematical risk found.** Lemma A.1, the end-to-end (⟸) numerics, the B freeness proof and the C simulation have
   all been checked (§2.2, §3.3, §4.2). The (⟹) directions reuse committed theorems.
8. **Bit sizes and density:** N shrinks by 7 (Antihydra), 12 (K215) and 27 (universal) orders of magnitude, but the main block stays dense (≈ `8 mT²` nonzeros),
   and entries have about 10⁵ (Antihydra) to 10⁷ (K215) bits. Fully exporting K215-ABC (≈ 1.4·10¹⁰ entries) is still impractical. Antihydra-ABC
   (≈ 1.5·10⁷ entries) is borderline.

---

## 8. Further reductions (not planned here)

* **B2** (relator sharing in Aanderaa–Cohen, §3.1): one relator per quadruple instead of 4, so with B1
  `mT ≈ 8(q + 3L + 3)`, about 4× smaller again (K215 ≈ 5·10⁵).
* **Triangles:** after (A) they are `12 mT` of `50 mT`. Tang's unfreezing uses two per frozen index (kernel vector
  `vTri`), so a smaller scheme needs a new Q5.
* **Pads** (B4): `mT = 6(1+r)`, −25%.
* **(C+) direction pruning:** Antihydra 42 → 33 quadruples.

---

## Appendix: artefacts in `lean/scratch-S/` (scratch only, not production)

| file | content | status |
|---|---|---|
| `Probe.lean` | Mathlib API names (`HNNExtension.of_injective`, `Monoid.Coprod.*`, `viaFintypeEmbedding`, `FreeGroup.map_injective`, …) | all exist |
| `Probe2.lean` | (B) freeness `fA_inj`, `fB_inj` | compiles |
| `Probe3.lean` | (A) `mm_pairMove`, slim types, `embS`, `M6S` | compiles |
| `Probe4.lean` | `M7 E p d = M7G (M6 E d) p`, `MutEquivFix ↔ MutEquivFixG` | compiles |
| `check_A.py` | end-to-end (⟸) with slim gadgets | 120/120 |
| `check_B.py` | free reduction of `w_i` | OK |
| `check_C.py` | std TM → modular machine (BB(2–4), Antihydra) | OK |
| `sizes.py` | all size numbers of §5.3 | reproduces committed Antihydra/K215 numbers |
